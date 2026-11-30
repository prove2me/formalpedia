-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.fsGk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:26:35.056188+00:00
-- url     : https://prove2.me/submissions/993505e9-ea30-4320-a20a-1fd6a3a2b8aa

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_51.hex_33.Thm_ReciprocityTheory_AnForm_P_fubiniStudy_first_term_nonneg
import Theorems.hex_18.hex_e3.Thm_ReciprocityTheory_AnForm_P_fubiniStudy_second_term_nonneg
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (k : Fin 2) {q : ℝ} (hq : 0 ≤ q) (hk : k = 1 → 0 < q) : 0 ≤ fsGk k q := by
  rcases finset_fin_two_eq_cases k with rfl | rfl
  · rw [fsGk_zero]
    exact fubiniStudy_first_term_nonneg hq
  · rw [fsGk_one]
    exact fubiniStudy_second_term_nonneg (hk rfl)
end ReciprocityTheory.AnForm.P
