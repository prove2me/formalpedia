-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_power_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:44:10.642589+00:00
-- url     : https://prove2.me/submissions/23796c52-8a69-4107-91b7-0bf88c7dae37

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_b4.hex_32.Thm_PriorAgnosticAgg_RegGen_weighted_quartic_band

universe u

namespace PriorAgnosticAgg

namespace WPow

lemma jensen {q w u v : ℝ} (hq : 1 ≤ q) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (w * u + (1 - w) * v) ^ q ≤ w * u ^ q + (1 - w) * v ^ q := by
  have h := (convexOn_rpow hq).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hv) hw0 (sub_nonneg.2 hw1) (by ring)
  simpa [smul_eq_mul] using h

end WPow

/-- **Weighted power means `(w x₁^p + (1-w) x₂^p)^{1/p}` with `1 ≤ p ≤ 4` are general-minimax for every
weight `w ∈ [0,1]`.** -/
theorem RegGen_weighted_power_mean_aux (w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  refine (RegGen_weighted_quartic_band.{u} w hw0 hw1).1 _ ?_ ?_
  · have : Measurable (fun q : ℝ × ℝ => (w * q.1 ^ p + (1 - w) * q.2 ^ p) ^ (1 / p)) := by
      fun_prop
    exact this
  · intro x₁ h₁ x₂ h₂
    obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
    have hap : 0 ≤ x₁ ^ p := Real.rpow_nonneg a0 p
    have hbp : 0 ≤ x₂ ^ p := Real.rpow_nonneg b0 p
    set S := w * x₁ ^ p + (1 - w) * x₂ ^ p with hS
    have S0 : 0 ≤ S := by
      have := mul_nonneg hw0 hap; have := mul_nonneg (sub_nonneg.2 hw1) hbp; linarith
    have hww : 0 ≤ w * (1 - w) := mul_nonneg hw0 (sub_nonneg.2 hw1)
    constructor
    · -- lower: 1 - Q_w(1-x) ≤ A_w ≤ M_{p,w}
      have hA0 : 0 ≤ w * x₁ + (1 - w) * x₂ := by
        have := mul_nonneg hw0 a0; have := mul_nonneg (sub_nonneg.2 hw1) b0; linarith
      have hJ := WPow.jensen hp1 hw0 hw1 a0 b0
      have hAM : w * x₁ + (1 - w) * x₂ ≤ S ^ (1 / p) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hA0 p) hJ (by positivity : (0:ℝ) ≤ 1 / p)
        rwa [← Real.rpow_mul hA0, mul_one_div_cancel hp0.ne', Real.rpow_one] at this
      have hA' : 1 - (w * x₁ + (1 - w) * x₂) ≤ Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [mul_nonneg hww (sq_nonneg (x₁ - x₂))]
      linarith
    · -- upper: M_{p,w} ≤ (w x₁⁴ + (1-w) x₂⁴)^{1/4}
      have hq : 1 ≤ 4 / p := by rw [le_div_iff₀ hp0]; linarith
      have hJ := WPow.jensen hq hw0 hw1 hap hbp
      have e1 : (x₁ ^ p) ^ (4 / p) = x₁ ^ 4 := by
        rw [← Real.rpow_mul a0, mul_div_cancel₀ _ hp0.ne']; norm_cast
      have e2 : (x₂ ^ p) ^ (4 / p) = x₂ ^ 4 := by
        rw [← Real.rpow_mul b0, mul_div_cancel₀ _ hp0.ne']; norm_cast
      rw [e1, e2] at hJ
      set Z := w * x₁ ^ 4 + (1 - w) * x₂ ^ 4 with hZ
      have Z0 : 0 ≤ Z := le_trans (Real.rpow_nonneg S0 _) hJ
      -- S^(1/p) = (S^(4/p))^(1/4) ≤ Z^(1/4) = √√Z
      have hsqrt : Real.sqrt (Real.sqrt Z) = Z ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Z0]; norm_num
      have h1 : S ^ (1 / p) = (S ^ (4 / p)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul S0]; congr 1; field_simp
      rw [hsqrt, h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg S0 _) hJ (by norm_num)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_power_mean_aux.{u} w p hw0 hw1 hp1 hp4
