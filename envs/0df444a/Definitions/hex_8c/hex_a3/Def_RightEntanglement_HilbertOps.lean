-- Prove2me | Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps
-- name    : RightEntanglement_HilbertOps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:55.788569+00:00
-- url     : https://prove2.me/theorems/8ca37fa4-2e85-5147-bf07-089644b9244c
-- title:
--   POVMs on Hilbert spaces and amplified matrices $M\otimes I_K$
-- statement:
--   A **POVM of bounded operators** on a complex inner product space $H$ is a finite family of positive operators summing to the identity.
--
--   $\mathbb C^\kappa\otimes K$ is the space of $\kappa$-tuples of vectors of $K$ with the $\ell^2$ norm, and $M\otimes I_K$ acts by $((M\otimes I_K)v)_k=\sum_j M_{kj}v_j$. For a unitary $U:H\cong\mathbb C^\kappa\otimes K$ and an operator $T$ on $H$, **$U$ carries $T$ to $M\otimes I_K$** if $UTU^{-1}=M\otimes I_K$.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Proposition 2, p. 11; Appendix A, p. 17; Theorem 16, p. 24

import Mathlib

namespace RightEntanglement

/-!
# POVMs on Hilbert spaces and amplified matrices `M ⊗ I_K`

L. Mančinska, arXiv:2610.06512v1, Proposition 2 (p. 11), Appendix A (p. 17), Theorem 16 (p. 24).

* `IsPOVMOp E`: a POVM of bounded operators on a complex inner product space: positive effects
  summing to the identity.
* `ℂ^κ ⊗ K` is encoded as `PiLp 2 (fun _ : κ => K)` (`κ`-tuples of vectors of `K` with the
  `ℓ²` norm), and `M ⊗ I_K` acts blockwise: `((M ⊗ I_K) v)_k = ∑_j M_{kj} v_j`.
* `IntertwinesAmpl U T M`: the unitary `U : H ≅ ℂ^κ ⊗ K` carries `T` to `M ⊗ I_K`, i.e.
  `U T U⁻¹ = M ⊗ I_K`.
-/

/-- A POVM of bounded operators on `H` with outcomes `α`. -/
def IsPOVMOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type*} [Fintype α]
    (E : α → H →L[ℂ] H) : Prop :=
  (∀ a, (E a).IsPositive) ∧ ∑ a, E a = 1

/-- `U T U⁻¹ = M ⊗ I_K` for a unitary identification `U : H ≅ ℂ^κ ⊗ K`. -/
def IntertwinesAmpl {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {κ : Type*} [Fintype κ]
    (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : κ => K)) (T : H →L[ℂ] H) (M : Matrix κ κ ℂ) : Prop :=
  ∀ (v : PiLp 2 (fun _ : κ => K)) (k : κ), U (T (U.symm v)) k = ∑ j, M k j • v j

end RightEntanglement


