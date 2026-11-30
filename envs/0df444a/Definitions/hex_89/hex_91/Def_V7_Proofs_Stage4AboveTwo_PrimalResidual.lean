-- Prove2me | Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
-- name    : V7_Proofs_Stage4AboveTwo_PrimalResidual
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:03:30.497797+00:00
-- url     : https://prove2.me/theorems/8991a59e-7978-47fa-8a6e-aaa80cef6ee1
-- title:
--   Primal Residual
-- statement:
--   Definitions and structural lemmas for Primal Residual, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
set_option autoImplicit true
namespace V7.Stage4AboveTwo
noncomputable def scalarYoungConstant (p : ℝ) : ℝ :=
  (p - 2) / p * (2 / (p * aboveUniformConstant p)) ^ (2 / (p - 2))
noncomputable def aboveMixedResidual (p : ℝ) (n : ℕ)
    (u dw : ScalarSeq) (A B : VectorSeq d) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((u k / 2) * (lpNorm (conjugateExponent p) (A k - A (k + 1))) ^ (2 : ℕ) +
      aboveUniformConstant p * (lpNorm p (B k - B (k + 1))) ^ p +
      dw k * pairing (A k - A (k + 1)) (B k - B (k + 1)))
end V7.Stage4AboveTwo


