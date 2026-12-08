-- Prove2me | solution 3 for ReciprocityTheory.AnForm.M.projLineChart0_target
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:44.505281+00:00
-- url     : https://prove2.me/submissions/0c20a752-9bce-4629-adb1-0414e0fc3411

import Definitions.hex_27.hex_51.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffOnFubiniStudyProfileInvNormSqFirst
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory OnePoint Filter Topology
noncomputable section
theorem solution : projectiveLineChartAtZero.target = Set.univ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold projectiveLineChartAtZero.target; try unfold Set.univ; first | rfl | ring | abel | norm_num | simp_all | grind)
