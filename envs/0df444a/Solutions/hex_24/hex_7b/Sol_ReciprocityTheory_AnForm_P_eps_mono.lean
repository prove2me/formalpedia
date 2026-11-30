-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.eps_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:04.544889+00:00
-- url     : https://prove2.me/submissions/cad0d49e-db45-4bba-ad67-a175c5a358a0

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_b4.hex_5b.Thm_ReciprocityTheory_AnForm_P_ell_ge_e
import Theorems.hex_76.hex_cb.Thm_ReciprocityTheory_AnForm_P_ell_anti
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
theorem _root_.solution {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t')
    (ht0 : t' ≤ Real.exp (-Real.exp (Real.exp 1))) : epsT 1 t ≤ epsT 1 t' := by
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  have h1 : Real.exp 1 ≤ Real.log (1 / t') := ell_ge_e ht' ht0
  have h2 : Real.exp 1 ≤ Real.log (1 / t) := ell_ge_e ht (le_trans htt' ht0)
  have h3 : Real.log (1 / t') ≤ Real.log (1 / t) := ell_anti ht htt'
  unfold epsT
  simp only [one_mul]
  exact Real.log_div_self_antitoneOn h1 h2 h3
end ReciprocityTheory.AnForm.P
