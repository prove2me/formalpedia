-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.projLineChart0_target
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:34.899749+00:00
-- url     : https://prove2.me/submissions/f6e57148-70c2-407e-b586-d25ef34be784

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
