-- Prove2me | solution 2 for ThreeSum.TernaryFrozenQueryStages.stageValue_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:39.74939+00:00
-- url     : https://prove2.me/submissions/67bde9b1-36fc-47c1-ab8c-9e1a15a640bd

import Mathlib
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryFrozenQueryStages
open ThreeSum.TernaryJointType ThreeSum.TernaryQuery ThreeSum.TernaryReconstruction
set_option maxHeartbeats 2000000
theorem solution {N : ℕ} (H : TritWord N→ℤ) : stageValue 0 H=H := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold stageValue; first | rfl | simp_all | ring | omega | grind | aesop)
