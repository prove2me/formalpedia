-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.CompatibleChartOperations.shearCLE_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:55.59508+00:00
-- url     : https://prove2.me/submissions/4f4199c7-5b9f-4721-8d0e-9a1db47a6203

import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_f4.hex_a4.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HomogeneousLiftHolomorphicOnSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open OnePoint
noncomputable section
open ReciprocityTheory.AnForm.M.CompatibleChartOperations
theorem solution (v : Fin 2 → ℂ) : shearCLE v 0 = v 0 - v 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
