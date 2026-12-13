import Mathlib

open scoped BigOperators

abbrev LauSpiderVertex (a k : ℕ) := Unit ⊕ (Fin k × Fin a)

private def lauSpiderAdj (a k : ℕ) : LauSpiderVertex a k → LauSpiderVertex a k → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr v => v.2.val = 0
  | .inr u, .inl _ => u.2.val = 0
  | .inr u, .inr v =>
    u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)

/-- The center joins the first vertex of each leg. The leg index is fixed along each path. -/
def lauSpider (a k : ℕ) : SimpleGraph (LauSpiderVertex a k) where
  Adj := lauSpiderAdj a k
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · simp only [lauSpiderAdj] at h ⊢
      exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl root => exact h
    | inr v =>
      change v.1 = v.1 ∧ (v.2.val + 1 = v.2.val ∨ v.2.val + 1 = v.2.val) at h
      have hStep := h.2
      omega⟩

abbrev LauLATLabeling {V : Type} (G : SimpleGraph V) :=
  (V ⊕ G.edgeSet) ≃ Set.Icc (1 : ℕ) (Nat.card V + Nat.card G.edgeSet)

noncomputable def lauLATWeight {V : Type} [Finite V] (G : SimpleGraph V)
    (L : LauLATLabeling G) (v : V) : ℕ := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  exact (L (.inl v)).val +
    ∑ e ∈ (Finset.univ : Finset G.edgeSet).filter (fun e => e.val ∈ G.incidenceSet v),
      (L (.inr e)).val

def lauLATLocal {V : Type} [Finite V] (G : SimpleGraph V) (L : LauLATLabeling G) : Prop :=
  ∀ u v, G.Adj u v → lauLATWeight G L u ≠ lauLATWeight G L v

noncomputable def lauLATCount {V : Type} [Finite V] (G : SimpleGraph V)
    (L : LauLATLabeling G) : ℕ := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.image (lauLATWeight G L)).card

/-- The exact minimum is a lower bound on every admissible labeling and is attained. -/
def lauHasLATNumber {V : Type} [Finite V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  (∀ L : LauLATLabeling G, lauLATLocal G L → m ≤ lauLATCount G L) ∧
  ∃ L : LauLATLabeling G, lauLATLocal G L ∧ lauLATCount G L = m

def wishpool_target_prop : Prop :=
    (∀ a : ℕ, 3 ≤ a →
      ∃ k₀ : ℕ, 0 < k₀ ∧
        ∀ k : ℕ, 3 ≤ k → k₀ ≤ k → lauHasLATNumber (lauSpider a k) 3) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ k₀ : ℕ, 0 < k₀ ∧ k₀ ≤ 15 * n - 5 ∧
        (∀ k : ℕ, 3 ≤ k → k₀ ≤ k → lauHasLATNumber (lauSpider (2 * n - 1) k) 3) ∧
        Set.Finite {k : ℕ | 3 ≤ k ∧ lauHasLATNumber (lauSpider (2 * n - 1) k) 2})
