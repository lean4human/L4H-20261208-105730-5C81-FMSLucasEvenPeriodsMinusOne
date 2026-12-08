# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fiebig–Mbirika–Spilker Question 5.3 on Equal Lucas Periods for q = −1 and Even p, m

## Original statement

    For every even parameter $p$ and even modulus $m>2$ in the setting below with $q=-1$, does the existence of the entry point $e_V(m)$ imply $\pi_U(m)=\pi_V(m)$?

## Source or original work

    Morgan Fiebig, aBa Mbirika, Jürgen Spilker, Period patterns, entry points, and orders in the Lucas sequences: theory and applications, arXiv:2408.14632v2 (25 December 2024). §5, Question 5.3, p. 32, extending Corollary 3.13 (p. 17).

## Definitions and assumptions

    Take a nonzero even integer $p$ and an even integer $m>2$. The paper’s nondegeneracy convention for $q=-1$ is equivalent to $p\ne0$, and $\gcd(q,m)=1$ holds automatically. The Lucas sequences $U=U(p,-1)$ and $V=V(p,-1)$ are defined by
    
    $$
    U_0=0,\quad U_1=1,\qquad V_0=2,\quad V_1=p,\qquad
    S_{n+2}=pS_{n+1}+S_n\quad(n\ge 0,\ S=U,V).
    $$
    
    For $S=U,V$, let $\pi_S(m)$ be the least positive integer $t$ with $S_t\equiv S_0\pmod m$ and $S_{t+1}\equiv S_1\pmod m$. The entry point $e_V(m)$ exists exactly when there is an integer $r>0$ with $V_r\equiv0\pmod m$. In that case $e_V(m)$ is the least such $r$.
