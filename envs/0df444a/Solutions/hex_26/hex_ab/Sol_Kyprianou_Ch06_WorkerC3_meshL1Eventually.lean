-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.meshL1Eventually
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:59:23.595676+00:00
-- url     : https://prove2.me/submissions/1854493f-c276-463f-8e74-c6cc9b5459ee

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A uniformly small square error and dominated pathwise convergence give an eventual L1 approximation. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y B : Ω → ℝ) (f Z : ℕ → Ω → ℝ)
    (hY : Integrable Y P) (hB : Integrable B P)
    (hf : ∀ k, Integrable (f k) P) (hZ : ∀ k, Measurable (Z k))
    (hbound : ∀ k, ∀ᵐ w ∂P, |Z k w| ≤ B w)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun k => Z k w) atTop (𝓝 (Y w)))
    (hsq : ∀ k, Integrable (fun w => (f k w-Z k w)^2) P)
    (ε : ℝ) (he : 0 < ε)
    (hvar : ∀ k, (∫ w, (f k w-Z k w)^2 ∂P) ≤ ε^2/16) :
    ∀ᶠ k in atTop, (∫ w, |f k w-Y w| ∂P) < ε := by
  have hZi (k : ℕ) : Integrable (Z k) P :=
    hB.mono' (hZ k).aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs] using hbound k)
  have hconv : Tendsto (fun k => ∫ w, |Z k w-Y w| ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ := P) (F := fun k w => |Z k w-Y w|) (f := fun _ => (0:ℝ))
      (fun w => B w+|Y w|)
      (fun k => ((hZi k).sub hY).abs.aestronglyMeasurable)
      (hB.add hY.abs)
      (fun k => by
        filter_upwards [hbound k] with w hw
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub_le (Z k w) 0 (Y w)).trans (by simp; linarith))
      (by
        filter_upwards [hlim] with w hw
        simpa only [sub_self,abs_zero] using (hw.sub (tendsto_const_nhds (x := Y w))).abs)
    simpa using h
  filter_upwards [hconv.eventually_lt_const (show 0 < ε/2 by positivity)] with k hk
  have hdi : Integrable (fun w => |f k w-Z k w|) P := ((hf k).sub (hZi k)).abs
  have hei : Integrable (fun w => ε/4 + (f k w-Z k w)^2/ε) P :=
    (integrable_const _).add ((hsq k).div_const ε)
  have hle : (∫ w, |f k w-Z k w| ∂P) ≤
      ∫ w, ε/4+(f k w-Z k w)^2/ε ∂P := by
    apply integral_mono_ae hdi hei
    filter_upwards with w
    have h := sq_nonneg (|f k w-Z k w|-ε/2)
    have hh : |f k w-Z k w|^2 = (f k w-Z k w)^2 := sq_abs _
    have hpos : 0 ≤ (ε/4+(f k w-Z k w)^2/ε-|f k w-Z k w|)*ε := by
      have he0 : ε ≠ 0 := ne_of_gt he
      field_simp
      nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hpos he)
  have hle2 : (∫ w, |f k w-Z k w| ∂P) ≤ ε/2 := by
    rw [integral_add (integrable_const _) ((hsq k).div_const ε),
      integral_const, integral_div] at hle
    simp at hle
    have hh := (div_le_div_of_nonneg_right (hvar k) he.le)
    have hcalc : (ε^2/16)/ε = ε/16 := by field_simp
    rw [hcalc] at hh
    linarith
  have ht : (∫ w, |f k w-Y w| ∂P) ≤
      (∫ w, |f k w-Z k w| ∂P)+(∫ w, |Z k w-Y w| ∂P) := by
    have hzi : Integrable (fun w => |Z k w-Y w|) P := ((hZi k).sub hY).abs
    rw [← integral_add hdi hzi]
    apply integral_mono_ae ((hf k).sub hY).abs (hdi.add ((hZi k).sub hY).abs)
    filter_upwards with w
    exact abs_sub_le _ _ _
  linarith
