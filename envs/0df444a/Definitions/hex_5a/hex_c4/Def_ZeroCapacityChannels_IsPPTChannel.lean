-- Prove2me | Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
-- name    : ZeroCapacityChannels_IsPPTChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:57.567021+00:00
-- url     : https://prove2.me/theorems/5ac43323-b579-5dd7-89f7-d3d9b3296c32
-- title:
--   Horodecki (entanglement-binding) channels: PPT Choi matrix
-- statement:
--   The **Choi matrix** of $\mathcal N:A\to B$ is $J=\sum_{i,j}|i\rangle\langle j|\otimes\mathcal N(|i\rangle\langle j|)$. A **Horodecki** (entanglement-binding) channel (p. 5) is one that "can only produce very weakly entangled states satisfying positive partial transposition". Formally: the partial transpose of its Choi matrix on the input factor,
--   $$J^{\Gamma}_{(i,k),(j,l)}=J_{(j,k),(i,l)},$$
--   is positive semidefinite.
--
--   **Formalization Note** The Choi matrix is unnormalized; normalizing it does not change positivity. Every output $(\mathrm{id}\otimes\mathcal N)(\rho)$ is PPT if and only if the Choi matrix is.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, p. 5 (PDF 5)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, p. 5
(PDF 5): "Another class of zero-capacity channels are entanglement-binding channels (14, 15), also
called 'Horodecki channels', which can only produce very weakly entangled states satisfying a
condition called positive partial transposition (16)."
-/

open Matrix
open scoped ComplexOrder

namespace ZeroCapacityChannels

/-- The (unnormalized) Choi matrix of `N`: `J = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)` on `A ⊗ B`,
`J_{(i,k),(j,l)} = N(|i⟩⟨j|)_{kl}`. -/
def choi {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : WildeQIT.QChannel a b) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun ik jl => N.apply (Matrix.single ik.1 jl.1 1) ik.2 jl.2

/-- A Horodecki (entanglement-binding) channel (p. 5): its Choi matrix has positive partial
transpose, `(T ⊗ id)(J) ≥ 0`, i.e. `J^Γ_{(i,k),(j,l)} = J_{(j,k),(i,l)}` is positive semidefinite.
Equivalently every output `(id ⊗ N)(ρ)` of the channel acting on half of a bipartite state is PPT. -/
def IsPPTChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : WildeQIT.QChannel a b) : Prop :=
  (Matrix.of fun ik jl : a × b => choi N (jl.1, ik.2) (ik.1, jl.2)).PosSemidef

end ZeroCapacityChannels


