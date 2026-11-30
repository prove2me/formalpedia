-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.projectiveLine_isRegFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:07:02.82374+00:00
-- url     : https://prove2.me/submissions/593141bc-ae3a-4979-a9d1-a298aec3c364

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_76.hex_cb.Thm_ReciprocityTheory_AnForm_P_ell_anti
import Theorems.hex_99.hex_f1.Thm_ReciprocityTheory_AnForm_P_ell_pos
import Theorems.hex_c1.hex_e1.Thm_ReciprocityTheory_AnForm_P_epsT_two
import Theorems.hex_f3.hex_d0.Thm_ReciprocityTheory_AnForm_P_eps_le_one
import Theorems.hex_24.hex_7b.Thm_ReciprocityTheory_AnForm_P_eps_mono
import Theorems.hex_c9.hex_f9.Thm_ReciprocityTheory_AnForm_P_eps_pos
import Theorems.hex_26.hex_b5.Thm_ReciprocityTheory_AnForm_P_llT_infty
import Theorems.hex_3a.hex_63.Thm_ReciprocityTheory_AnForm_P_llT_ne
import Theorems.hex_c4.hex_32.Thm_ReciprocityTheory_AnForm_P_llT_psh
import Theorems.hex_5d.hex_3d.Thm_ReciprocityTheory_AnForm_P_llT_smooth
import Theorems.hex_14.hex_a2.Thm_ReciprocityTheory_AnForm_P_logell_big
import Theorems.hex_cb.hex_f1.Thm_ReciprocityTheory_AnForm_P_logell_pos
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_AnForm_P_mem_boundary_projectiveLine
import Theorems.hex_e9.hex_e4.Thm_ReciprocityTheory_AnForm_P_one_le_exp_one
import Theorems.hex_0a.hex_1b.Thm_ReciprocityTheory_AnForm_P_projectiveLineLogLog_le_neg_one
import Theorems.hex_18.hex_7f.Thm_ReciprocityTheory_AnForm_P_projectiveLine_weight_ge_exp_one
import Theorems.hex_60.hex_72.Thm_ReciprocityTheory_AnForm_P_rW_pos
import Theorems.hex_14.hex_09.Thm_ReciprocityTheory_AnForm_P_rm_ge_left
import Theorems.hex_e8.hex_d3.Thm_ReciprocityTheory_AnForm_P_rm_ge_right
import Theorems.hex_cf.hex_09.Thm_ReciprocityTheory_AnForm_P_rm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : IsRegFamily p1 fsPot fsPot projectiveLinePairSection fsPot llw llT 2 T0 := by
  refine ⟨Real.exp_pos _, (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.exp_pos _))), fun t ht ht0 => ?_⟩
  have hη := eps_pos ht ht0
  have hL := logell_pos ht ht0
  have hℓ := ell_pos ht ht0
  have hr3 : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht.le _
  refine ⟨llT_smooth t ht ht0, ?_, ?_, ?_, llT_psh t ht ht0, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = OnePoint.infty
    · subst hy; rw [llT_infty]; linarith
    · rw [llT_ne t hy]
      have := rm_le (η := epsT 1 t) (a := llw y) (b := -Real.log (Real.log (1 / t))) (m := 0) hη.le
        (by linarith [projectiveLineLogLog_le_neg_one y]) (by linarith)
      linarith [eps_le_one ht ht0]
  · intro y hy
    rw [llT_ne t (fun h => hy ((mem_boundary_projectiveLine y).2 h))]
    exact rm_ge_left _ _ _
  · intro y
    by_cases hy : y = OnePoint.infty
    · subst hy; rw [llT_infty]; linarith
    · rw [llT_ne t hy]
      have := rm_ge_right (epsT 1 t) (llw y) (-Real.log (Real.log (1 / t)))
      linarith
  · intro y hy hr
    rw [llT_ne t (fun h => hy ((mem_boundary_projectiveLine y).2 h)), epsT_two]
    have hc : -Real.log (Real.log (1 / t)) ≤ llw y := by
      rw [llw]; exact neg_le_neg (Real.log_le_log (rW_pos y) hr)
    have := rm_le hη.le (le_refl (llw y)) hc
    linarith
  · intro y hy
    rw [llT_ne t (fun h => hy ((mem_boundary_projectiveLine y).2 h)), epsT_two]
    have hrp := rW_pos y
    have hre := projectiveLine_weight_ge_exp_one y
    have h1 : Real.log (rW fsPot projectiveLinePairSection y) - Real.log (Real.log (1 / t)) ≤
        rW fsPot projectiveLinePairSection y / Real.log (1 / t) := by
      rw [← Real.log_div hrp.ne' hℓ.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hrp hℓ)
      linarith
    have h2 : rW fsPot projectiveLinePairSection y / Real.log (1 / t) ≤ epsT 1 t * rW fsPot projectiveLinePairSection y := by
      have e : epsT 1 t * rW fsPot projectiveLinePairSection y =
          Real.log (Real.log (1 / t)) * rW fsPot projectiveLinePairSection y / Real.log (1 / t) := by
        unfold epsT; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hℓ.le
      have := logell_big ht ht0
      nlinarith [one_le_exp_one]
    have hc : -Real.log (Real.log (1 / t)) ≤ llw y + epsT 1 t * rW fsPot projectiveLinePairSection y := by
      rw [llw]; linarith
    have hm : llw y ≤ llw y + epsT 1 t * rW fsPot projectiveLinePairSection y := by
      have := mul_nonneg hη.le hrp.le; linarith
    have := rm_le hη.le hm hc
    have h5 : epsT 1 t / 2 ≤ epsT 1 t * rW fsPot projectiveLinePairSection y := by nlinarith [one_le_exp_one]
    linarith
  · intro t' htt' ht0' y
    have ht' : 0 < t' := lt_of_lt_of_le ht htt'
    have hη' := eps_pos ht' ht0'
    have hmono := eps_mono ht htt' ht0'
    have hc : -Real.log (Real.log (1 / t)) ≤ -Real.log (Real.log (1 / t')) :=
      neg_le_neg (Real.log_le_log (ell_pos ht' ht0') (ell_anti ht htt'))
    rw [epsT_two]
    by_cases hy : y = OnePoint.infty
    · subst hy; rw [llT_infty, llT_infty]; linarith
    · rw [llT_ne t hy, llT_ne t' hy]
      have := rm_le (m := ReciprocityTheory.AnForm.A.regMax (epsT 1 t') ![llw y, -Real.log (Real.log (1 / t'))])
        hη.le (rm_ge_left _ _ _) (le_trans hc (rm_ge_right _ _ _))
      linarith
end ReciprocityTheory.AnForm.P
