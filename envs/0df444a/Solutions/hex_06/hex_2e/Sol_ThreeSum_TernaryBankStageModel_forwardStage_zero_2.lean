-- Prove2me | solution 2 for ThreeSum.TernaryBankStageModel.forwardStage_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:51.309926+00:00
-- url     : https://prove2.me/submissions/3bab068a-639c-4ca2-9b9c-fc11b9bdd6cf

import Mathlib
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_87.hex_e7.Def_Submission_ThreeSum_TernaryBankStageModel
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 120000
theorem solution {N : ℕ} (F : TritWord N→ℤ) : forwardStage 0 F=F := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
