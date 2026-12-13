# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual Local Antimagic Total Chromatic Number Three for Regular Spiders

## Original statement

    For every integer $a\ge 3$, does there exist a positive integer $k_0(a)$ such that $\chi_{\mathrm{lat}}(\operatorname{Sp}(a^{[k]}))=3$ for every integer $k\ge 3$ with $k\ge k_0(a)$?
    
    Moreover, for each integer $n\ge 2$, the conjecture states that the set of integers $k\ge 3$ with $\chi_{\mathrm{lat}}(\operatorname{Sp}((2n-1)^{[k]}))=2$ is finite and that one may choose $k_0(2n-1)\le 15n-5$.

## Source or original work

    Gee-Choon Lau. Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices. arXiv:2612.16288v1, 2026. Page 13, Section 3, Conjecture 3.2, both sentences.

## Definitions and assumptions

    The graph $\operatorname{Sp}(a^{[k]})$ is a finite simple tree obtained from $k$ disjoint paths of $a$ edges each by identifying one endpoint of each path into one central vertex. It has $p=ak+1$ vertices and $q=ak$ edges.
    
    A local antimagic total labeling of a graph $G$ is a bijection $h$ from the disjoint union of $V(G)$ and $E(G)$ to $\{1,\dots,p+q\}$. The weight at a vertex $v$ is $w_h(v)=h(v)+\sum_{e\ni v}h(e)$. Adjacent vertices must have distinct weights. The number $\chi_{\mathrm{lat}}(G)$ is the minimum number of distinct vertex weights among all such labelings.
