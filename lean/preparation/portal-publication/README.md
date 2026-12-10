# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arslan–İnce Question 2.7 on γ-rectangular Apéry sets under nice gluing

## Original statement

    For a numerical semigroup $T=\langle m_1,\ldots,m_r\rangle$ with $m_1<\cdots<m_r$ its minimal generators, its Apéry set is $\operatorname{Ap}(T)=\{x\in T:x-m_1\notin T\}$. The order of $x\in T$ is the maximum coefficient sum over its representations in the minimal generators. For $j\ge2$, define $\gamma_j$ as the largest $h\in\mathbb N_0$ for which $hm_j\in\operatorname{Ap}(T)$, the order of $hm_j$ is $h$, and exactly one coefficient vector represents $hm_j$ with that order. The Apéry set is $\gamma$-rectangular if
    $$
    \operatorname{Ap}(T)=\left\{\sum_{j=2}^{r} b_jm_j : b_j\in\mathbb N_0,\ 0\le b_j\le\gamma_j\right\}.
    $$
    
    Let $S_1=\langle n_1,\ldots,n_\ell\rangle$ be a numerical semigroup with a $\gamma$-rectangular Apéry set, and let $S_2=\mathbb N_0=\langle 1\rangle$. Take $p,q>0$ and $a_1,\ldots,a_\ell\in\mathbb N_0$ with
    $$
    p=\sum_{i=1}^{\ell} a_i n_i,\qquad q\le\sum_{i=1}^{\ell}a_i,\qquad \gcd(p,q)=1.
    $$
    Assume $p\ne1$, $q\notin\{n_1,\ldots,n_\ell\}$ and $p\notin\{qn_1,\ldots,qn_\ell\}$. Does the nice gluing $S=\langle qn_1,\ldots,qn_\ell,p\rangle$ always have a $\gamma$-rectangular Apéry set, computed using the minimal generators of $S$?

## Source or original work

    Feza Arslan and Özgür İnce, Complete Intersection Monomial Curves and Free Resolutions. Accepted manuscript, arXiv:2611.40032v1 (29 November 2026). First published online 26 November 2025, Communications in Algebra 54(6) (2026), 2432–2441. DOI 10.1080/00927872.2025.2583313. §2, Question 2.7, printed and PDF p. 4. The preceding paragraph asks whether the restriction that p lie outside the base Apéry set can be dropped for γ-rectangularity. Theorem 2.9, p. 5, gives the two-generator case. Gluing and nice gluing are defined in Definitions 2.1 and 2.2, p. 2.

## Definitions and assumptions

    A numerical semigroup is a cofinite additive submonoid of $\mathbb N_0$. The displayed generators of $S_1$ are positive and form its minimal generating set, with $n_1$ the multiplicity. The coprimality and the three exclusions are the conditions of Definition 2.1 for $S_2=\langle1\rangle$. The length inequality is the additional condition in Definition 2.2. Apéry membership means that the element is not the multiplicity plus another semigroup element.
