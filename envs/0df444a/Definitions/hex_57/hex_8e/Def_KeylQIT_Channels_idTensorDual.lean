-- Prove2me | Definitions.hex_57.hex_8e.Def_KeylQIT_Channels_idTensorDual
-- name    : KeylQIT_Channels_idTensorDual
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:47.349813+00:00
-- url     : https://prove2.me/theorems/578e485f-7dcd-5d66-b7e8-4f3fddd352c9
-- title:
--   The bipartite operator $(\mathrm{Id}\otimes T^*)\sigma$ of the duality lemma (2.17)
-- statement:
--   Let $T:B(H_1)\to B(K)$ be linear (Heisenberg picture) and $T^*$ its dual (Schrödinger picture), $\operatorname{tr}(T^*(\tau)A)=\operatorname{tr}(\tau\,T(A))$ (p. 20). For an operator $\sigma$ on $H\otimes K$, $(\mathrm{Id}\otimes T^*)\sigma$ is the operator on $H\otimes H_1$ characterised by
--   $$\operatorname{tr}\big[((\mathrm{Id}\otimes T^*)\sigma)(B\otimes A)\big]=\operatorname{tr}\big[\sigma\,(B\otimes T(A))\big]\quad\text{for all }B\in B(H),\ A\in B(H_1).$$
--   In coordinates, $((\mathrm{Id}\otimes T^*)\sigma)_{(a,i),(b,j)}=\operatorname{tr}[\sigma\,(E_{ba}\otimes T(E_{ji}))]$, with $E_{xy}$ the matrix units.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (2.17), p. 21, with the dual map of p. 20

import Mathlib

open scoped Matrix Kronecker

namespace KeylQIT.Channels

/-- `(Id ⊗ T*) σ`, Keyl, arXiv:quant-ph/0202122v1, Equation (2.17), p. 21, for a linear map
`T : B(H₁) → B(K)` (Heisenberg picture) with Schrödinger dual `T*` (`tr(T*(τ) A) = tr(τ T(A))`,
p. 20) and `Id` the identity on `B*(H)`. For `σ ∈ B*(H ⊗ K)` it is the operator on `H ⊗ H₁`
characterised by `tr[((Id ⊗ T*) σ) (B ⊗ A)] = tr[σ (B ⊗ T(A))]` for all `B ∈ B(H)`, `A ∈ B(H₁)`;
its matrix entries are `((Id ⊗ T*) σ)_{(a,i),(b,j)} = tr[σ (E_{ba} ⊗ T(E_{ji}))]`, with `E_{xy}`
the matrix units. -/
def idTensorDual {n n1 k : Type} [Fintype n] [DecidableEq n] [Fintype n1] [DecidableEq n1]
    [Fintype k] (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ) (σ : Matrix (n × k) (n × k) ℂ) :
    Matrix (n × n1) (n × n1) ℂ :=
  fun p q => (σ * (Matrix.single q.1 p.1 (1 : ℂ) ⊗ₖ T (Matrix.single q.2 p.2 (1 : ℂ)))).trace

end KeylQIT.Channels


