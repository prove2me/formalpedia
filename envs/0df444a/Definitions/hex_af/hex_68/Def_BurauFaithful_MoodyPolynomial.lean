-- Prove2me | Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
-- name    : BurauFaithful_MoodyPolynomial
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:26:22.457824+00:00
-- url     : https://prove2.me/theorems/af687921-a3bb-5a17-932e-78016b82f3a1
-- title:
--   The Moody polynomial $\mathbb M_\Phi$ of a braid, in homological form
-- statement:
--   Let $n\ge 3$ and let $D_n$ be the disk with marked points $p_1,\dots,p_n$ and boundary basepoint $p_*$. Let $\alpha$ be the horizontal arc from $p_1$ to $p_2$, and $\beta^*_3$ the standard arc from $p_*$ to $p_3$. For a braid $\Phi\in B_n$, Bharathram, Birman and Brendle define the **Moody polynomial** as
--
--   $$\mathbb M_\Phi \;=\; M\bigl(\alpha,(\beta^*_3)\Phi\bigr) \;=\; \sum_{\ell\in\mathbb Z}\bigl(t^\ell\tilde\alpha,\widetilde{(\beta^*_3)\Phi}\bigr)\,t^\ell \;\in\; \mathbb Z[t,t^{-1}],$$
--
--   the generating function of algebraic intersection numbers of lifts to the infinite cyclic cover $\widetilde{D}_n$. Equivalently it is $\sum_i \epsilon_i t^{k_i}$, summed over the crossings of $\alpha$ with $(\beta^*_3)\Phi$.
--
--   The paper observes that $\mathbb M_\Phi$ depends only on the class of $(\beta^*_3)\Phi$ in $H_1(\widetilde D_n,\{\tilde p_*\})\cong\mathbb Z[t,t^{-1}]^n$. That class is the third row of the Burau matrix $\rho_n(\Phi)$, which is the Fox Jacobian of Artin's (right) action on $\pi_1(D_n,p_*)$. Pairing with the lift of $\alpha$ is the linear form $A\mapsto tA_{31}-A_{32}$. This file defines the resulting **homological Moody polynomial** of $\Phi\in B_{n+3}$:
--
--   $$\operatorname{moody}(\Phi) \;=\; t\cdot\rho(\Phi)_{3,1} \;-\; \rho(\Phi)_{3,2}.$$
--
--   When $\Phi$ fixes $p_3$, this equals $(1-t)\,\mathbb M_\Phi$ up to a unit $\pm t^k$ and up to the substitution $t\mapsto t^{-1}$ fixed by orientation conventions. Inequalities $\mathbb M_{X}\neq\mathbb M_{Y}$ between Moody polynomials are therefore faithfully expressed by $\operatorname{moody}(X)\neq\operatorname{moody}(Y)$.
--
--   The Moody polynomial is the obstruction behind Moody's criterion (Theorem 2.3 of the paper): if $\mathbb M_{\Phi\cdot\Gamma}\neq\mathbb M_\Gamma$ for some $\Gamma$, then $\Phi\notin\ker\rho_n$. The paper uses it to prove faithfulness of $\rho_4$ on $\mathrm{Brun}_4$.
--
--   **Formalization Note** Matrix indices are $0$-based in Lean (row `2`, columns `0` and `1`). The identification was checked numerically: on 2,039 random braids on $3$ and $4$ strands fixing $p_3$, $t\rho_{31}-\rho_{32}$ vanished exactly when the arc $(\beta^*_3)\Phi$ can be isotoped off $\alpha$. This is the behaviour Moody's theorem predicts, and the other sign or power choices fail it.
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2, Section 2 (Moody polynomials, pp. 3-5: definition of M(alpha, beta), its planar form, and the remark that M_Phi is well defined on the homology class of a lift of (beta*_3)Phi in H_1 of the cover); J. A. Moody, Bull. AMS 25 (1991); S. Bigelow, Geom. Topol. 3 (1999), Section 2.

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

/-!
# The Moody polynomial of a braid, in homological form

For `n ≥ 3`, let `α` be the arc in the punctured disk `D_n` joining `p₁` to `p₂` and `β*₃` the arc
from the boundary basepoint `p*` to `p₃`. The Moody polynomial of a braid `Φ` is
`M_Φ = M(α, (β*₃)Φ) = Σ_ℓ (t^ℓ α̃, β̃) t^ℓ` (Bharathram–Birman–Brendle, arXiv:2607.05283, §2).
It depends only on the class of `(β*₃)Φ` in `H₁(D̃_n, {p̃*})`, which is the third row of the
Burau matrix `ρ_n(Φ)` (the Fox Jacobian of Artin's right action on `π₁(D_n, p*)`), and pairing with
the lift of `α` gives the linear form `A ↦ t·A₃₁ - A₃₂`.

We record this homological form: `moodyPoly n Φ = t·ρ(Φ)₃₁ - ρ(Φ)₃₂` for `Φ ∈ B_{n+3}`. When `Φ`
fixes `p₃` it equals `(1 - t)·M_Φ` up to a unit `±t^k` of `ℤ[t, t⁻¹]` (and up to the substitution
`t ↦ t⁻¹` fixed by orientation conventions). Indices are `0`-based in Lean: row `2`, columns `0, 1`.
-/

namespace BurauFaithful

open LaurentPolynomial BraidsLinksMCG

/-- The (homological) Moody polynomial `t·ρ_{n+3}(Φ)₃₁ - ρ_{n+3}(Φ)₃₂` of a braid on `n + 3`
strands. -/
noncomputable def moodyPoly (n : ℕ) (Φ : ArtinBraidGroup (n + 3)) : LaurentPolynomial ℤ :=
  T 1 * (burauRep (n + 3) Φ : Matrix (Fin (n + 3)) (Fin (n + 3)) (LaurentPolynomial ℤ)) 2 0 -
    (burauRep (n + 3) Φ : Matrix (Fin (n + 3)) (Fin (n + 3)) (LaurentPolynomial ℤ)) 2 1

end BurauFaithful


