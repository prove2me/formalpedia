-- Prove2me | Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
-- name    : ZeroCapacityChannels_IsSymmetricChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:22.538338+00:00
-- url     : https://prove2.me/theorems/b9bdc4ba-f790-5d45-9f05-0d42f68252de
-- title:
--   Symmetric channels: output and environment interchangeable
-- statement:
--   A channel $\mathcal S:C\to D$ is **symmetric** (p. 4) when the joint state of its output and environment is symmetric under interchange. Formally, there is an isometry $V:C\to D\otimes F$ ($V^\dagger V=I$) whose environment $F$ is a copy of $D$, such that for every input $\rho$:
--   - $\mathcal S(\rho)=\operatorname{Tr}_F(V\rho V^\dagger)$;
--   - $V\rho V^\dagger$ is invariant under the swap $D\leftrightarrow F$.
--
--   **Formalization Note** $D$ and $F$ are both indexed by the output type `d`, and the swap is `submatrix Prod.swap Prod.swap`. The conditions are imposed for every operator $\rho$. Density matrices span all operators, so this is the same as imposing them for every state.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, p. 4 (PDF 4)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, p. 4
(PDF 4): "One class consists of channels for which the joint quantum state of the output and
environment is symmetric under interchange. These 'symmetric channels' …".
-/

open Matrix

namespace ZeroCapacityChannels

/-- A symmetric channel `S : C → D`: it has a Stinespring isometry `V : C → D ⊗ F` whose
environment `F` is a copy of the output `D` (`F ≅ D`, both indexed by `d`), such that the joint
output–environment state `V ρ V†` is invariant under interchanging `D` and `F` for every input
`ρ` (p. 4). `S(ρ) = Tr_F(V ρ V†)`. The conditions are imposed for every operator `ρ`, which is the
same as for every density matrix by linearity. -/
def IsSymmetricChannel {c d : Type} [Fintype c] [Fintype d] [DecidableEq c]
    (S : WildeQIT.QChannel c d) : Prop :=
  ∃ V : Matrix (d × d) c ℂ, Vᴴ * V = 1 ∧
    (∀ ρ : Matrix c c ℂ, S.apply ρ = ptraceRight (V * ρ * Vᴴ)) ∧
    ∀ ρ : Matrix c c ℂ, (V * ρ * Vᴴ).submatrix Prod.swap Prod.swap = V * ρ * Vᴴ

end ZeroCapacityChannels


