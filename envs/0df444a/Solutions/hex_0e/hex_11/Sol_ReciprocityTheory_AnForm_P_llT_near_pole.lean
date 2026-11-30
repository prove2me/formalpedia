-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_near_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:04.272285+00:00
-- url     : https://prove2.me/submissions/a3950fbd-8f37-4b18-a38c-8a0aee9f50b5

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_38.hex_06.Thm_ReciprocityTheory_AnForm_P_rm_eq_right
import Theorems.hex_26.hex_b5.Thm_ReciprocityTheory_AnForm_P_llT_infty
import Theorems.hex_2b.hex_67.Thm_ReciprocityTheory_AnForm_P_llT_chart_eq
import Theorems.hex_38.hex_e2.Thm_ReciprocityTheory_AnForm_M_projLineAtlas_chart1
import Theorems.hex_99.hex_f1.Thm_ReciprocityTheory_AnForm_P_ell_pos
import Theorems.hex_c9.hex_f9.Thm_ReciprocityTheory_AnForm_P_eps_pos
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_c7.hex_3d.Thm_ReciprocityTheory_AnForm_P_projectiveLine_second_chart_symm_of_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) : ∃ δ > 0, ∀ w : Fin 1 → ℂ,
    fsQ w < δ → llT t (projectiveLineChartAtInfinity.symm w) = -Real.log (Real.log (1 / t)) := by
  have hℓ := ell_pos ht ht0
  have hM : 0 < Real.log (1 / t) * Real.exp (epsT 1 t) := mul_pos hℓ (Real.exp_pos _)
  refine ⟨Real.exp (-(Real.log (1 / t) * Real.exp (epsT 1 t))), Real.exp_pos _, fun w hw => ?_⟩
  by_cases h0 : w 0 = 0
  · rw [projectiveLine_second_chart_symm_of_eq h0, llT_infty]
  · have e1 := llT_chart_eq t 1 w (fun _ => h0)
    rw [projLineAtlas_chart1] at e1
    rw [e1]
    apply rm_eq_right (eps_pos ht ht0).le
    have hq : 0 < fsQ w := by unfold fsQ; have := norm_pos_iff.2 h0; positivity
    have hinv : Real.exp (Real.log (1 / t) * Real.exp (epsT 1 t)) < (fsQ w)⁻¹ :=
      (lt_inv_comm₀ (Real.exp_pos _) hq).2 (by rwa [← Real.exp_neg])
    have h2 : 2 * fsGk 1 (fsQ w) = Real.log (1 + (fsQ w)⁻¹) := by rw [fsGk_one, fubiniStudyProfileInv]; ring
    have h3 : Real.log (1 / t) * Real.exp (epsT 1 t) < Real.log (1 + (fsQ w)⁻¹) := by
      have := Real.log_lt_log (Real.exp_pos _)
        (show Real.exp (Real.log (1 / t) * Real.exp (epsT 1 t)) < 1 + (fsQ w)⁻¹ by linarith)
      rwa [Real.log_exp] at this
    have h4 : Real.log (Real.log (1 / t) * Real.exp (epsT 1 t)) ≤
        Real.log (Real.exp 1 + 2 * fsGk 1 (fsQ w)) :=
      Real.log_le_log hM (by rw [h2]; linarith [Real.exp_pos 1])
    have h5 : Real.log (Real.log (1 / t) * Real.exp (epsT 1 t)) = Real.log (Real.log (1 / t)) + epsT 1 t := by
      rw [Real.log_mul hℓ.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
end ReciprocityTheory.AnForm.P
