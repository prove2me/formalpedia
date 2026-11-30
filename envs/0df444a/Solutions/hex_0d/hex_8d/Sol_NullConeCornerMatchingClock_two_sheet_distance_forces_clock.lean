-- Prove2me | solution 1 for NullConeCornerMatchingClock.two_sheet_distance_forces_clock
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:57:40.936172+00:00
-- url     : https://prove2.me/submissions/678991fb-a020-49b5-84ce-2173fe6f59a6

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set
open scoped Interval

noncomputable section

namespace LocalProof

theorem distance_forces_clock {distance d J : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hJ : 0 < J)
    (bound : distance ^ 2 ≤ 8*d / (1-d) * (Real.log (J/d) + 2)) :
    d * Real.exp ((1-d) * distance ^ 2 / (8*d) - 2) ≤ J := by
  have hp : 0 < 1 - d := sub_pos.mpr hd1
  have hk : 0 < 8 * d := by positivity
  have hr : (1-d) * distance ^ 2 / (8*d) ≤ Real.log (J/d) + 2 := by
    apply (div_le_iff₀ hk).2
    have hb := mul_le_mul_of_nonneg_left bound hp.le
    rw [show (1-d) * (8*d / (1-d) * (Real.log (J/d)+2)) =
      (Real.log (J/d)+2) * (8*d) by field_simp] at hb
    exact hb
  have h := Real.exp_le_exp.mpr (show (1-d) * distance ^ 2 / (8*d) - 2 ≤
    Real.log (J/d) by linarith)
  rw [Real.exp_log (div_pos hJ hd)] at h
  simpa [mul_comm] using (le_div_iff₀ hd).1 h

theorem two_sheet_distance_forces_clock
    {D L R JL JR d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hD : 0 ≤ D) (hJL : 0 < JL) (hJR : 0 < JR) (hMatch : D ≤ L + R)
    (hL : L ^ 2 ≤ 8*d / (1-d) * (Real.log (JL/d) + 2))
    (hR : R ^ 2 ≤ 8*d / (1-d) * (Real.log (JR/d) + 2)) :
    d * Real.exp ((1-d)*D^2/(32*d)-2) ≤ JL + JR := by
  have hFor (length J : ℝ) (hJ : 0 < J) (hLen : D/2 ≤ length)
      (hBound : length ^ 2 ≤ 8*d / (1-d) * (Real.log (J/d) + 2)) :
      d * Real.exp ((1-d)*D^2/(32*d)-2) ≤ J := by
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ D/2)
      ((by positivity : 0 ≤ D/2).trans hLen)).2 hLen
    have hc : (1-d)*D^2/(32*d) = (1-d)*(D/2)^2/(8*d) := by
      field_simp
      ring
    have hx : (1-d)*D^2/(32*d)-2 ≤ (1-d)*length^2/(8*d)-2 := by
      rw [hc]
      have hmul := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd1.le)
      linarith [div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 8*d)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hd.le).trans
      (distance_forces_clock hd hd1 hJ hBound)
  by_cases hleft : D/2 ≤ L
  · exact (hFor L JL hJL hleft hL).trans (le_add_of_nonneg_right hJR.le)
  · have hright : D/2 ≤ R := by linarith
    exact (hFor R JR hJR hright hR).trans (le_add_of_nonneg_left hJL.le)

end LocalProof

theorem solution
    {D L R JL JR d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hD : 0 ≤ D) (hJL : 0 < JL) (hJR : 0 < JR) (hMatch : D ≤ L + R)
    (hL : L ^ 2 ≤ 8*d / (1-d) * (Real.log (JL/d) + 2))
    (hR : R ^ 2 ≤ 8*d / (1-d) * (Real.log (JR/d) + 2)) :
    d * Real.exp ((1-d)*D^2/(32*d)-2) ≤ JL + JR := by
  exact LocalProof.two_sheet_distance_forces_clock hd hd1 hD hJL hJR hMatch hL hR
