-- Prove2me | solution 1 for Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:47:01.395914+00:00
-- url     : https://prove2.me/submissions/6be40a2b-19a6-4c23-8b24-c656df610cbb

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (g h : ℝ → ℝ → ℝ) (R d e : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : ∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * g q t / t) (Ioi 0))
    (hh : ∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * h q t / t) (Ioi 0))
    (hclose : ∀ q t : ℝ, 0 < q → 0 < t → |g q t - h q t| ≤ R*t)
    (hgd : Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t) / q) atTop (𝓝 d))
    (hhe : Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * h q t / t) / q) atTop (𝓝 e)) :
    0 < d ↔ 0 < e := by
  let U (q : ℝ) := ∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t
  let V (q : ℝ) := ∫ t in Ioi (0:ℝ), Real.exp (-t) * h q t / t
  have hWint : IntegrableOn (fun t : ℝ => R * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul R
  have hWI : (∫ t in Ioi (0:ℝ), R * Real.exp (-t)) = R := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hBoth (q : ℝ) (hq : 0 < q) : U q ≤ V q + R ∧ V q ≤ U q + R := by
    have hLe : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
        Real.exp (-t) * g q t / t - Real.exp (-t) * h q t / t ≤ R * Real.exp (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hbound := (abs_le.mp (hclose q t hq ht')).2
      rw [← sub_div, ← mul_sub]
      apply (div_le_iff₀ ht').mpr
      calc
        _ ≤ Real.exp (-t) * (R*t) := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
        _ = _ := by ring
    have hGe : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
        Real.exp (-t) * h q t / t - Real.exp (-t) * g q t / t ≤ R * Real.exp (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hbound := (abs_le.mp (hclose q t hq ht')).1
      rw [← sub_div, ← mul_sub]
      apply (div_le_iff₀ ht').mpr
      calc
        _ ≤ Real.exp (-t) * (R*t) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = _ := by ring
    have h₁ := integral_mono_ae ((hg q hq).sub (hh q hq)) hWint hLe
    have h₂ := integral_mono_ae ((hh q hq).sub (hg q hq)) hWint hGe
    change (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t - Real.exp (-t) * h q t / t) ≤
      (∫ t in Ioi (0:ℝ), R * Real.exp (-t)) at h₁
    rw [integral_sub (hg q hq) (hh q hq), hWI] at h₁
    change (∫ t in Ioi (0:ℝ), Real.exp (-t) * h q t / t - Real.exp (-t) * g q t / t) ≤
      (∫ t in Ioi (0:ℝ), R * Real.exp (-t)) at h₂
    rw [integral_sub (hh q hq) (hg q hq), hWI] at h₂
    change U q - V q ≤ R at h₁
    change V q - U q ≤ R at h₂
    exact ⟨by linarith, by linarith⟩
  have h₁ : ∀ᶠ q : ℝ in atTop, Real.exp (U q) / q ≤ Real.exp R * (Real.exp (V q) / q) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    have h := Real.exp_le_exp.mpr (hBoth q hq).1
    rw [Real.exp_add] at h
    calc
      _ ≤ (Real.exp (V q) * Real.exp R) / q := div_le_div_of_nonneg_right h hq.le
      _ = _ := by ring
  have h₂ : ∀ᶠ q : ℝ in atTop, Real.exp (V q) / q ≤ Real.exp R * (Real.exp (U q) / q) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    have h := Real.exp_le_exp.mpr (hBoth q hq).2
    rw [Real.exp_add] at h
    calc
      _ ≤ (Real.exp (U q) * Real.exp R) / q := div_le_div_of_nonneg_right h hq.le
      _ = _ := by ring
  have hde : d ≤ Real.exp R * e := le_of_tendsto_of_tendsto hgd (tendsto_const_nhds.mul hhe) h₁
  have hed : e ≤ Real.exp R * d := le_of_tendsto_of_tendsto hhe (tendsto_const_nhds.mul hgd) h₂
  constructor
  · intro hpos
    by_contra! hbad
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos R).le hbad
    linarith
  · intro hpos
    by_contra! hbad
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos R).le hbad
    linarith
