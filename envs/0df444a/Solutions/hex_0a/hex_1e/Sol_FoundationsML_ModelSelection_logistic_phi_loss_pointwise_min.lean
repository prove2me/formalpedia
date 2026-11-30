-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_phi_loss_pointwise_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:58:41.976651+00:00
-- url     : https://prove2.me/submissions/eecb907b-cde2-492a-8b77-e8d127953fb1

import Mathlib

theorem solution (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ u : ℝ, -(η * Real.logb 2 η) - (1 - η) * Real.logb 2 (1 - η) ≤
        η * Real.logb 2 (1 + Real.exp (-u)) + (1 - η) * Real.logb 2 (1 + Real.exp u)) ∧
      (0 < η → η < 1 →
        η * Real.logb 2 (1 + Real.exp (-Real.log (η / (1 - η)))) +
            (1 - η) * Real.logb 2 (1 + Real.exp (Real.log (η / (1 - η)))) =
          -(η * Real.logb 2 η) - (1 - η) * Real.logb 2 (1 - η)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ a b : ℝ, 0 ≤ a → 0 < b → a - b ≤ a * (Real.log a - Real.log b) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · simp; linarith
    · have h := Real.one_sub_inv_le_log_of_pos (div_pos ha' hb)
      rw [Real.log_div ha'.ne' hb.ne', inv_div] at h
      have : a * (1 - b / a) = a - b := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h ha'.le]
  refine ⟨fun u => ?_, fun hp hq => ?_⟩
  · have e1 : 0 < 1 + Real.exp (-u) := by positivity
    have e2 : 0 < 1 + Real.exp u := by positivity
    set b1 := (1 + Real.exp (-u))⁻¹ with hb1
    set b2 := (1 + Real.exp u)⁻¹ with hb2
    have pb1 : 0 < b1 := inv_pos.mpr e1
    have pb2 : 0 < b2 := inv_pos.mpr e2
    have hsum : b1 + b2 = 1 := by
      rw [hb1, hb2, Real.exp_neg]
      have := Real.exp_pos u
      field_simp
      ring
    have k1 := key η b1 h0 pb1
    have k2 := key (1 - η) b2 (by linarith) pb2
    have l1 : Real.log b1 = -Real.log (1 + Real.exp (-u)) := by rw [hb1, Real.log_inv]
    have l2 : Real.log b2 = -Real.log (1 + Real.exp u) := by rw [hb2, Real.log_inv]
    simp only [Real.logb]
    rw [l1] at k1
    rw [l2] at k2
    have : -(η * (Real.log η / Real.log 2)) - (1 - η) * (Real.log (1 - η) / Real.log 2) -
        (η * (Real.log (1 + Real.exp (-u)) / Real.log 2) +
          (1 - η) * (Real.log (1 + Real.exp u) / Real.log 2)) =
        -(η * (Real.log η + Real.log (1 + Real.exp (-u))) +
          (1 - η) * (Real.log (1 - η) + Real.log (1 + Real.exp u))) / Real.log 2 := by
      field_simp
      ring
    have hnum : 0 ≤ η * (Real.log η + Real.log (1 + Real.exp (-u))) +
          (1 - η) * (Real.log (1 - η) + Real.log (1 + Real.exp u)) := by
      have := add_le_add k1 k2
      have h3 : η - b1 + (1 - η - b2) = 0 := by linarith
      nlinarith
    have : -(η * (Real.log η + Real.log (1 + Real.exp (-u))) +
          (1 - η) * (Real.log (1 - η) + Real.log (1 + Real.exp u))) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
    linarith
  · have h1η : 0 < 1 - η := by linarith
    have hr : 0 < η / (1 - η) := div_pos hp h1η
    have ea : Real.exp (-Real.log (η / (1 - η))) = (1 - η) / η := by
      rw [Real.exp_neg, Real.exp_log hr, inv_div]
    have eb : Real.exp (Real.log (η / (1 - η))) = η / (1 - η) := Real.exp_log hr
    have fa : 1 + (1 - η) / η = η⁻¹ := by field_simp; ring
    have fb : 1 + η / (1 - η) = (1 - η)⁻¹ := by field_simp; ring
    rw [ea, eb, fa, fb]
    simp only [Real.logb, Real.log_inv]
    ring
