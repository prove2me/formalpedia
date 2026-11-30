-- Prove2me | Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
-- name    : V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:10:08.484921+00:00
-- url     : https://prove2.me/theorems/1da7b19b-48b6-481a-9348-9832c896a0cf
-- title:
--   Hessian Continuity
-- statement:
--   Definitions and structural lemmas for Hessian Continuity, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
noncomputable def hessianCoordConstant (r theta : ℝ) (d : ℕ) : ℝ :=
  4 * theta *
    (|2 * theta / r - 1| * r * lpAmbientConstant r d + (r - 1))
noncomputable def hessianAmbientConstant (r theta : ℝ) (d : ℕ) : ℝ :=
  hessianCoordConstant r theta d * lpAmbientConstant r d ^ (2 * theta - 2)
end V7.Stage5AboveTwoLower.S5AHessianContinuity


