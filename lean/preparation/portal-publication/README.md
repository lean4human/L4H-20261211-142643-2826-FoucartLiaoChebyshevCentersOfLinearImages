# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Foucart and Liao’s conjecture on Chebyshev centers of linear images

## Original statement

    Let $(c_0,d_0,t_0)$ be any optimal triple of the semidefinite program in Theorem Two, specialized to the common bound and the identity map on the noise space.
    
    $$
    \begin{aligned}
    \underset{c,d\ge0,\ t\in\mathbb R}{\operatorname{minimize}}\quad
     & c\varepsilon^2+d\bigl(\varepsilon^2-\|y\|_2^2\bigr)+t\\
    \text{subject to}\quad
     & cP^*P+d\Lambda^*\Lambda\succeq Q^*Q,\\
     & \begin{pmatrix}
     cP^*P+d\Lambda^*\Lambda & d\Lambda^*y\\
     dy^*\Lambda & t
     \end{pmatrix}\succeq0 .
    \end{aligned}
    $$
    
    Choose any minimizer of the corresponding regularization problem.
    
    $$
    f_0\in\underset{f\in H}{\operatorname{argmin}}\,
    \bigl(c_0\|Pf\|_H^2+d_0\|y-\Lambda f\|_2^2\bigr).
    $$
    
    Is $Qf_0$ always the Chebyshev center of $Q(C)$ in $Z$? Equivalently, does the following inequality hold?
    
    $$
    \sup_{f\in C}\|Qf-Qf_0\|_Z \ \le\
    \sup_{f\in C}\|Qf-z\|_Z
    \qquad\text{for every }z\in Z\,?
    $$

## Source or original work

    Simon Foucart and Chunyang Liao, S-Procedure Relaxation: a Case of Exactness Involving Chebyshev Centers. Section Five, Question Three, page thirteen of the preprint first posted in October 2023.

## Definitions and assumptions

    Let $H$ and $Z$ be finite-dimensional real Hilbert spaces. For any observation dimension $m$, let $P:H\to H$, $\Lambda:H\to\mathbb R^m$, and $Q:H\to Z$ be linear, with $Q\ne\mathrm{Id}_H$ and $\ker P\cap\ker\Lambda=\{0\}$. The identity exclusion applies when $Z=H$. For any datum $y\in\mathbb R^m$ and common bound $\varepsilon>0$, suppose that
    $$
    C=\{f\in H:\|Pf\|_H\le\varepsilon,\ \|y-\Lambda f\|_2\le\varepsilon\}
    $$
    is nonempty. Write $A^*$ for a Hilbert-space adjoint and $\succeq$ for the positive semidefinite order.
