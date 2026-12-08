-- Prove2me | Definitions.hex_3e.hex_34.Def_KeylQIT_EntMeasures_bipTensor
-- name    : KeylQIT_EntMeasures_bipTensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:06.778673+00:00
-- url     : https://prove2.me/theorems/3e344ec2-c5ce-5f78-8d95-7981d554f11d
-- title:
--   Tensor product of bipartite operators with Alice's factors to the left
-- statement:
--   For $\sigma$ on $\mathcal H\otimes\mathcal K$ and $\rho$ on $\mathcal H'\otimes\mathcal K'$, $\sigma\otimes\rho$ is regarded as an operator on $(\mathcal H\otimes\mathcal H')\otimes(\mathcal K\otimes\mathcal K')$ ("all Alice particles to the left and all Bob particles to the right", pp. 62–63): its entry at $\big(((x,x'),(y,y')),((u,u'),(v,v'))\big)$ is $\sigma_{(x,y),(u,v)}\,\rho_{(x',y'),(u',v')}$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 5.1.1, pp. 62–63 (reshuffling of tensor factors)

import Mathlib

namespace KeylQIT.EntMeasures

/-- **Tensor product of two bipartite operators, Alice's factors to the left** (Keyl,
*Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, pp. 62–63: "in `ρ ⊗ ρ`
we have to reshuffle tensor factors", "all Alice particles to the left and all Bob particles to
the right"). For `σ` on `H ⊗ K` and `ρ` on `H' ⊗ K'`, `σ ⊗ ρ` is regarded as an operator on
`(H ⊗ H') ⊗ (K ⊗ K')`:
`(σ ⊗ ρ)(((x, x'), (y, y')), ((u, u'), (v, v'))) = σ((x, y), (u, v)) · ρ((x', y'), (u', v'))`.

**Formalization Note** `H = ℂ^a`, `K = ℂ^b`, `H' = ℂ^{a'}`, `K' = ℂ^{b'}`; Alice holds `a × a'`
and Bob `b × b'`. -/
def bipTensor {a b a' b' : Type} (σ : Matrix (a × b) (a × b) ℂ)
    (ρ : Matrix (a' × b') (a' × b') ℂ) :
    Matrix ((a × a') × (b × b')) ((a × a') × (b × b')) ℂ :=
  Matrix.of fun z w => σ (z.1.1, z.2.1) (w.1.1, w.2.1) * ρ (z.1.2, z.2.2) (w.1.2, w.2.2)

end KeylQIT.EntMeasures


