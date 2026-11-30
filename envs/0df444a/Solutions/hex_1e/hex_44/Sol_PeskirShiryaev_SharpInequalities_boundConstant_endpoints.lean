-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.boundConstant_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:10.707828+00:00
-- url     : https://prove2.me/submissions/a8a1c455-c2fa-4d56-8581-a17afde32aa5

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open PeskirShiryaev.SharpInequalities

theorem solution (c : ℝ) (hc : 1 < c) :
    c ^ 2 / (Real.exp 1 * (c - 1)) =
        c * vStar c * Real.log (c / (vStar c * (c - 1))) ∧
    uStar c = uStar c + (1 - uStar c) * Real.log (uStar c - 1)
        - (c + Real.log (c - 1)) * (uStar c - 1) ∧
    sStar c + (1 - sStar c) * Real.log (sStar c - 1)
        - (c + Real.log (c - 1)) * (sStar c - 1) =
      c * sStar c * Real.log (c / (sStar c * (c - 1))) := by
  have hc1 : 0 < c - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : c / (vStar c * (c - 1)) = Real.exp 1 := by
      unfold vStar; field_simp
    rw [h1, Real.log_exp]; unfold vStar; field_simp
  · have h1 : uStar c - 1 = Real.exp (-c) / (c - 1) := by
      unfold uStar; rw [Real.exp_neg]; field_simp; ring
    have h2 : Real.log (uStar c - 1) = -c - Real.log (c - 1) := by
      rw [h1, Real.log_div (Real.exp_pos _).ne' hc1.ne', Real.log_exp]
    rw [h2]; ring
  · have h1 : sStar c - 1 = 1 / (c - 1) := by unfold sStar; field_simp; ring
    have h2 : c / (sStar c * (c - 1)) = 1 := by unfold sStar; field_simp
    rw [h1, h2, Real.log_one, one_div, Real.log_inv]; unfold sStar; field_simp; ring
