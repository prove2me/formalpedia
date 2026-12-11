-- Prove2me | solution 1 for PNPMission.Zwick.zwick_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T12:35:39.020758+00:00
-- url     : https://prove2.me/submissions/895e88c9-f365-4ba9-ae80-b1543d98d942

import Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound
open Real
namespace PNPMission.Zwick

/-- Sharpness of the local analytic bound: the witness triple `(-1/3,-1/3,-1/3)`
has clause score `1` and rounded score `3/4 + 3·arcsin(979/3000)/(2π)`, which is
at most `9088/10000`. -/
private theorem roundedScore_at_witness :
    roundedScore (979/1000) (-1/3) (-1/3) (-1/3) ≤ 9088 / 10000 := by
  -- The key arcsine estimate `arcsin (979/3000) ≤ π * (397/3750)`.
  have harc : Real.arcsin (979/3000) ≤ π * (397/3750) := by
    set q : ℝ := 397 / 3750 with hq
    set y : ℝ := π * q with hy
    have hqpos : (0 : ℝ) < q := by rw [hq]; norm_num
    have hypos : 0 < y := by rw [hy]; positivity
    have hL : (3141592 / 1000000 : ℝ) ≤ π := by
      have h := Real.pi_gt_d6
      have h' : (3.141592 : ℝ) = 3141592 / 1000000 := by norm_num
      linarith
    have hU : π ≤ (3141593 / 1000000 : ℝ) := by
      have h := Real.pi_lt_d6
      have h' : (3.141593 : ℝ) = 3141593 / 1000000 := by norm_num
      linarith
    have hylb : (3141592 / 1000000) * q ≤ y := by
      rw [hy]
      exact mul_le_mul_of_nonneg_right hL hqpos.le
    have hyub : y ≤ (3141593 / 1000000) * q := by
      rw [hy]
      exact mul_le_mul_of_nonneg_right hU hqpos.le
    have hyq : y ^ 3 ≤ ((3141593 / 1000000) * q) ^ 3 :=
      pow_le_pow_left₀ hypos.le hyub 3
    have hcub : (979 / 3000 : ℝ) ≤
        (3141592 / 1000000) * q - ((3141593 / 1000000) * q) ^ 3 / 6 := by
      rw [hq]; norm_num
    have hsin : (979 / 3000 : ℝ) ≤ Real.sin y := by
      have hs := Real.sin_gt_sub_cube hypos
      have hstep : (3141592 / 1000000) * q - ((3141593 / 1000000) * q) ^ 3 / 6
          ≤ y - y ^ 3 / 6 := by
        linarith [hyq, hylb]
      linarith [hs, hstep, hcub]
    have hrange : y ∈ Set.Icc (-(π / 2)) (π / 2) := by
      refine ⟨by linarith [hypos, Real.pi_pos], ?_⟩
      have hUq : (3141593 / 1000000) * q ≤ π / 2 := by
        rw [hq]; nlinarith [Real.pi_gt_d6]
      linarith [hyub, hUq]
    have hx : (979 / 3000 : ℝ) ∈ Set.Icc (-1) 1 := by
      constructor <;> norm_num
    have hle := (Real.arcsin_le_iff_le_sin hx hrange).mpr hsin
    simpa [hy] using hle
  -- Rewrite the rounded score in terms of the arcsine.
  have hrew : roundedScore (979/1000) (-1/3) (-1/3) (-1/3)
      = 3 / 4 + 3 * Real.arcsin (979 / 3000) / (2 * π) := by
    unfold roundedScore
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    rw [show (979 / 1000 : ℝ) * (-1/3) = -(979 / 3000) by norm_num]
    rw [Real.arcsin_neg]
    field_simp
    ring
  rw [hrew]
  have hstep : 3 * Real.arcsin (979 / 3000) / (2 * π) ≤ 3 * (π * (397 / 3750)) / (2 * π) := by
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2 * π)
    exact mul_le_mul_of_nonneg_left harc (by norm_num)
  have hcancel : 3 * (π * (397 / 3750)) / (2 * π) = 397 / 2500 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith [hstep, hcancel]

end PNPMission.Zwick

open PNPMission.Zwick

theorem solution : ∀ ρ : ℝ, AnalyticBound (979/1000) ρ → ρ ≤ 9088 / 10000 := by
  intro ρ h
  have hloc : Local (-1/3) (-1/3) (-1/3) := by
    unfold Local
    norm_num
  have hbound := h (-1/3) (-1/3) (-1/3)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hloc
  have hscore : score (-1/3) (-1/3) (-1/3) = 1 := by
    unfold score
    norm_num
  rw [hscore, mul_one] at hbound
  exact hbound.trans roundedScore_at_witness
