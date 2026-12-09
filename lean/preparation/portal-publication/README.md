# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chang–Shrock conjecture on the degree-(L−1) eigenvalue of the toroidal honeycomb Potts transfer matrix

## Original statement

    Let $L=L_y$ be the even transverse width of a toroidal honeycomb-lattice strip, let $d=L-1$, and take $q$ and $v$ to be indeterminates. Write $T=T_{Z,\mathrm{hc},L,d}$ for the Potts transfer operator on the degree-$d$ labelled connectivity states over $R=\mathbb{Z}[q,v]$. Prove that for every even $L\ge 2$ this operator has eigenvalue
    
    $$
    \lambda=v^{2(L-1)}(v+q)^2.
    $$
    
    That is, there exists a nonzero vector $w$ in this degree block such that $Tw=\lambda w$.

## Source or original work

    Shu-Chiuan Chang and Robert Shrock, Transfer Matrices for the Partition Function of the Potts Model on Toroidal Lattice Strips, arXiv:cond-mat/0506274v1 (13 June 2005), Physica A 364 (2006), 231–262, DOI 10.1016/j.physa.2005.08.076. §V.C, printed p. 32, honeycomb conjecture after equation (5.20) and its Potts form in the last line of equation (5.21).

## Definitions and assumptions

    The connectivity states form a basis of a free $R$-module. Each state has $L-1$ distinct marks, one per marked block. It either consists of $L$ singleton blocks with one unmarked site, or consists of one cyclically adjacent marked double block and $L-2$ marked singleton blocks.
    
    Number the slice sites from $1$ to $L$, with indices taken cyclically. Let $J_{a,b}$ act by joining the blocks of sites $a,b$. It fixes a state if the sites are in the same block, merges an unmarked singleton into a marked block when possible, and gives zero if the sites belong to different marked blocks. Let $D_i$ detach site $i$. It multiplies a state by $q$ at an unmarked singleton, splits off an unmarked singleton from a marked double block, and gives zero at a marked singleton. Extend these actions $R$-linearly. In the order of equations (2.34)–(2.35), set
    
    $$
    \begin{aligned}
    V &= \prod_{i=1}^{L}(vI+D_i), \\
    H_1 &= \prod_{i=1}^{L/2}(I+vJ_{2i-1,2i}), \\
    H_2 &= \prod_{i=1}^{L/2}(I+vJ_{2i,2i+1}), \\
    T &= (VH_2)(VH_1).
    \end{aligned}
    $$
    
    The last factor of $H_2$ includes the seam bond from $L$ to $1$. At $L=2$ the same formulas give a degenerate strip. The smallest nondegenerate width in §II is $4$.
