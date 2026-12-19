-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_37
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:11:16.011718+00:00
-- url     : https://prove2.me/submissions/c368b021-8db1-4a60-b7f0-1b2b5084b15f

import Theorems.hex_d3.hex_ff.Thm_TestableSanitization_Robust_lemma_34
import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary

open MeasureTheory
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) (f : Pt d → ℝ)
    (hf : IsClassifier f) (x x' : Pt d) :
    |(∫ z, f (x + δ • z) ∂(U d)) - ∫ z, f (x' + δ • z) ∂(U d)| ≤
      2 * Real.sqrt d / δ * ‖x - x'‖ := by


  let A := {w : Pt d | f w = 1}
  have hm : MeasurableSet A := measurableSet_eq_fun hf.1 measurable_const
  have avg (y : Pt d) : (∫ z, f (y + δ • z) ∂U d) = (ballLaw y δ A).toReal * 2 - 1 := by
    let T := fun z : Pt d => y + δ • z
    have ht : Measurable T := by unfold T; fun_prop
    have h : (fun z => f (y + δ • z)) =
        fun z => (T ⁻¹' A).indicator (fun _ => (2:ℝ)) z - 1 := by
      funext z
      change f (T z) = _
      rcases hf.2 (T z) with hz|hz <;> norm_num [Set.indicator,A,hz]
    rw [h,integral_sub ((integrable_const _).indicator (ht hm)) (integrable_const _),
      integral_indicator_const _ (ht hm),integral_const,ballLaw,Measure.map_apply ht hm]
    simp [measureReal_def,T]
  have htv : ENNReal.ofReal |(ballLaw x δ A).toReal - (ballLaw x' δ A).toReal| ≤
      tvDist (ballLaw x δ) (ballLaw x' δ) :=
    le_iSup_of_le A (le_iSup_of_le hm le_rfl)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : Real.sqrt (((d:ℝ)+1)/(2*Real.pi)) ≤ Real.sqrt d := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hle := htv.trans (lemma_34 d hd δ hδ x x').2.2.2
  have hmin : 0 ≤ min (1:ℝ) (Real.sqrt (((d:ℝ)+1)/(2*Real.pi)) * (‖x-x'‖ / δ)) := by
    apply le_min <;> positivity
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hmin] at hu
  have hb := (hu.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [avg,avg,show ∀ a b : ℝ, a * 2 - 1 - (b * 2 - 1) = 2 * (a-b) by intros; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
