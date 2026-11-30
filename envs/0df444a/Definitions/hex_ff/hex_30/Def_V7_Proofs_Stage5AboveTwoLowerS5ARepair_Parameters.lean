-- Prove2me | Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
-- name    : V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:00:44.431103+00:00
-- url     : https://prove2.me/theorems/ff302980-53e8-44ba-94b7-92a1f5074546
-- title:
--   Parameters
-- statement:
--   Definitions and structural lemmas for Parameters, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/Parameters.lean

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5ARepair
noncomputable def repairTheta (p : ℝ) (d : ℕ) : ℝ :=
  1 + (Stage5AboveTwoLower.kernelR0 p d - 2) /
    (100 * Stage5AboveTwoLower.kernelR0 p d)
end V7.Stage5AboveTwoLower.S5ARepair


