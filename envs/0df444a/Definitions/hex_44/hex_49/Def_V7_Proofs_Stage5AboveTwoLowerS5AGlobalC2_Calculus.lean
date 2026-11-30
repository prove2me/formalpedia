-- Prove2me | Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
-- name    : V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:17:05.948726+00:00
-- url     : https://prove2.me/theorems/4449b13a-f30d-4f99-b183-d6a7d5e86867
-- title:
--   Calculus
-- statement:
--   Definitions and structural lemmas for Calculus, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair
noncomputable def kernelFDerivDerivative (r theta : ℝ) (x : Point d) :
    Point d →L[ℝ] (Point d →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (Point d) (Point d) (Point d →L[ℝ] ℝ))
    (pairingCLMCLM (d := d)) (kernelHessian r theta x)
end V7.Stage5AboveTwoLower.S5AGlobalC2


