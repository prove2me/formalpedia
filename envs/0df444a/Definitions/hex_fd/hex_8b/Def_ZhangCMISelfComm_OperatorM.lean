-- Prove2me | Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
-- name    : ZhangCMISelfComm_OperatorM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:58.660292+00:00
-- url     : https://prove2.me/theorems/fd8b29c4-b2d8-533c-bcd0-a493eaa58bf2
-- title:
--   The operator $M=(\rho_{AB}^{1/2}\otimes 1_C)(1_A\otimes\rho_B^{-1/2}\otimes 1_C)(1_A\otimes\rho_{BC}^{1/2})$ of Theorem 2.1
-- statement:
--   For an operator $\rho=\rho_{ABC}$ on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$,
--   $$M=(\rho_{AB}^{1/2}\otimes 1_C)(1_A\otimes\rho_B^{-1/2}\otimes 1_C)(1_A\otimes\rho_{BC}^{1/2}),$$
--   where $\rho_{AB},\rho_B,\rho_{BC}$ are the partial traces of $\rho$ and $\rho_B^{-1/2}$ is the generalized inverse square root (inverse square root on the support of $\rho_B$, $0$ on its kernel).
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Theorem 2.1, p. 4

import Mathlib
import Definitions.hex_8a.hex_5b.Def_ZhangCMISelfComm_MatrixFunctions
import Definitions.hex_12.hex_7e.Def_ZhangCMISelfComm_Tripartite

noncomputable section

namespace ZhangCMISelfComm

/-!
# The operator `M` of Theorem 2.1

L. Zhang, arXiv:1212.5023v2, Theorem 2.1, p. 4:
`M = (ρ_AB^{1/2} ⊗ 1_C)(1_A ⊗ ρ_B^{-1/2} ⊗ 1_C)(1_A ⊗ ρ_BC^{1/2})`,
with every reduced state a partial trace of the given `ρ_ABC` and `ρ_B^{-1/2}` the generalized
inverse square root (`minvsqrt`, `0` on the kernel of `ρ_B`).
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- `M = (ρ_AB^{1/2} ⊗ 1_C)(1_A ⊗ ρ_B^{-1/2} ⊗ 1_C)(1_A ⊗ ρ_BC^{1/2})`. -/
def opM (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  padAB (msqrt (margAB ρ)) * padB (minvsqrt (margB ρ)) * padBC (msqrt (margBC ρ))

end ZhangCMISelfComm


