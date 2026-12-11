# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Run distribution of strictly flattened Fubini rankings

## Original statement

    A Fubini ranking on $n$ indexed competitors is a tuple $(r_1,\ldots,r_n)\in\{1,\ldots,n\}^n$ in which each occupied rank satisfies $r_i=1+\#\{p:r_p<r_i\}$. A run is a maximal contiguous strictly increasing block. Equal adjacent ranks start a new run. The ranking is strictly flattened if the run leaders are strictly increasing from left to right. Let $s(n,k)$ be the number of these rankings with exactly $k$ runs.
    
    Section 4.1 of the source asks for formulas for the entire run distribution. The later manuscript Run polynomials of strictly flattened Fubini rankings gives a coefficient formula. For each integer $j\geq0$, define
    $$P_j(x,u)=\prod_{i=1}^{j}\left(1+x\left[1+u\left((1+x)^i-1\right)\right]\right),\qquad P_0(x,u)=1.$$
    
    Prove that for every pair of integers $n,k\geq1$,
    $$s(n,k)=[x^{n-1}u^{k-1}]\sum_{r=0}^{n-1}\sum_{j=0}^{r}(-1)^{r-j}\binom{r}{j}P_j(x,u).$$
    Here $[x^a u^b]$ means the coefficient of the indicated monomial in a bivariate polynomial. The outer sum ranges over the possible numbers of occupied ranks after the first.

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson, Enumerating flat Fubini rankings, The Art of Discrete and Applied Mathematics, accepted manuscript (received 12 May 2025, accepted 6 May 2026), DOI 10.26493/2590-9770.1883.9e1. Section 4.1, pp. 18–19, Table 2 and the final paragraph. Definitions in Sections 1–2, pp. 2–3 and 5–7.

## Definitions and assumptions

    The domain is all positive integers $n,k$, with zero counts for impossible run counts. The product for $j=0$ is empty and equals $1$. Arithmetic in the alternating sum is over the integers. Lean uses zero-based positions and ranks, represented as functions from Fin n to Fin n. The first position is a run leader and any later position is a run leader exactly when its preceding entry is weakly greater. The two polynomial layers have outer variable $x$ and inner variable $u$, so coefficient extraction is performed first in $x$ and then in $u$.
