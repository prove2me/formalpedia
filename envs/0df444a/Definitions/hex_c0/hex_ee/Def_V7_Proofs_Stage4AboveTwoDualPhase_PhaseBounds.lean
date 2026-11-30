-- Prove2me | Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
-- name    : V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:51:35.596663+00:00
-- url     : https://prove2.me/theorems/c0ee1f8a-ef3e-57d1-bce1-f74399403c3c
-- title:
--   Phase Bounds
-- statement:
--   Definitions and structural lemmas for Phase Bounds, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
set_option autoImplicit true
namespace V7.Stage4AboveTwoDualPhase
noncomputable def plateauU (p eta : ℝ) (n : ℕ) : ScalarSeq :=
  fun k ↦ if k < n then
    aboveGamma p eta n * ((k : ℝ) + 1) ^ (2 : ℕ)
  else aboveGamma p eta n * (n : ℝ) ^ (2 : ℕ)
noncomputable def plateauDw (p eta : ℝ) (n : ℕ) : ScalarSeq :=
  fun k ↦ plateauU p eta n k -
    (if k = 0 then 0 else plateauU p eta n (k - 1))
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7


