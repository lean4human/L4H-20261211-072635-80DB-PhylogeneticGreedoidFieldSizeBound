# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A uniform field-size bound for concave phylogenetic maximizers

## Original statement

    Let $T$ be a finite rooted tree with root $r$ and edge set $E(T)$, and let $X$ be any subset of its leaves. For $e\in E(T)$, let $X(e)$ be the set of leaves in $X$ whose path from $r$ traverses $e$. Take a totally ordered abelian group $\Gamma$ and, for each edge $e$, a discretely concave function $\phi_e\colon\{0,\ldots,|X(e)|\}\to\Gamma$. For $S\subseteq X$, define
    $$
    \Psi_\phi(S)=\sum_{e\in E(T)}\phi_e\bigl(|S\cap X(e)|\bigr).
    $$
    Let $\mathcal M_\phi$ consist of all subsets $S\subseteq X$ for which $\Psi_\phi(U)\le\Psi_\phi(S)$ for every $U\subseteq X$ with $|U|=|S|$.
    
    Does there exist a function $B\colon\mathbb N\to\mathbb N$ such that, for every such choice and every field $F$ with $|F|\ge B(|X|)$, one square matrix $A$ over $F$, with rows indexed in order by $[|X|]$ and columns labelled by $X$, satisfies
    $$
    \det A_{[|S|],\,S}\ne 0\quad\Longleftrightarrow\quad S\in\mathcal M_\phi
    \qquad\text{for every }S\subseteq X?
    $$
    Such a matrix represents $\mathcal M_\phi$ as a Gaussian elimination greedoid over $F$.

## Source or original work

    Darij Grinberg and Benjamin Liber, Positive Greedoids from Concave Phylogenetic Functions, arXiv version one. Section Six, Question Six dot Two, on page thirty-two.

## Definitions and assumptions

    The order on $\Gamma$ is invariant under translation. Discrete concavity means
    $$
    \phi_e(j-1)-\phi_e(j)\le\phi_e(j)-\phi_e(j+1)
    \qquad\text{for }1\le j<|X(e)|.
    $$
    Here $[k]=\{1,\ldots,k\}$, the columns of a minor use the order inherited from any fixed ordering of $X$, and the empty minor has determinant $1$. The selected leaf set $X$ may be empty. The field $F$ may be finite or infinite and have any characteristic. A strictly increasing transformation of $\Psi_\phi$ that depends only on the subset cardinality preserves $\mathcal M_\phi$.
