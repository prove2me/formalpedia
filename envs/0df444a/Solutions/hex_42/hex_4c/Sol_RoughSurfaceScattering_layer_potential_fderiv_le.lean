-- Prove2me | solution 1 for RoughSurfaceScattering.layer_potential_fderiv_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:07:05.157038+00:00
-- url     : https://prove2.me/submissions/b71f47e8-2f51-47e9-bc3e-ac43d7250db9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
import Theorems.hex_55.hex_b8.Thm_RoughSurfaceScattering_impedance_kernel_regularity_upper

open MeasureTheory
open RoughSurfaceScattering

lemma lpf_smul_norm (c : ℂ) (T : R2 →L[ℝ] ℂ) : ‖c • T‖ ≤ ‖c‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)

lemma lpf_hasFDeriv (K : R2 → ℝ → ℂ) (ρ : ℝ → ℂ) (A : ℝ → ℝ) (x : R2) (r : ℝ) (hr : 0 < r)
    (w : ℝ → ℝ) (hw : Integrable w) (C M L : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hρ : ∀ t, ‖ρ t‖ ≤ M) (hA : ∀ t, 0 ≤ A t ∧ A t ≤ L) (hρc : Continuous ρ) (hAc : Continuous A)
    (hKc : ∀ z ∈ Metric.ball x r, Continuous (K z))
    (hK'c : Continuous (fun t => fderiv ℝ (fun z => K z t) x))
    (hKb : ∀ z ∈ Metric.ball x r, ∀ t, ‖K z t‖ ≤ C * w t)
    (hK'b : ∀ z ∈ Metric.ball x r, ∀ t, ‖fderiv ℝ (fun z => K z t) z‖ ≤ C * w t)
    (hKd : ∀ z ∈ Metric.ball x r, ∀ t, DifferentiableAt ℝ (fun z => K z t) z) :
    HasFDerivAt (fun z => ∫ t, K z t * ρ t * (A t : ℂ))
      (∫ t, (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) x) x := by
  have hL : 0 ≤ L := le_trans (hA 0).1 (hA 0).2
  have hAn : ∀ t, ‖ρ t * (A t : ℂ)‖ ≤ M * L := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
    exact mul_le_mul (hρ t) (hA t).2 (hA t).1 hM
  have hρA : Continuous fun t => ρ t * (A t : ℂ) := hρc.mul (Complex.continuous_ofReal.comp hAc)
  have hfun : ∀ z, (fun t => K z t * ρ t * (A t : ℂ)) = fun t => K z t * (ρ t * (A t : ℂ)) :=
    fun z => funext fun t => mul_assoc _ _ _
  simp_rw [hfun]
  have hball : Metric.ball x r ∈ nhds x := Metric.ball_mem_nhds x hr
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z t => K z t * (ρ t * (A t : ℂ)))
    (F' := fun z t => (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) z)
    (bound := fun t => M * L * (C * w t))
    hball ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hball] with z hz
    exact ((hKc z hz).mul hρA).aestronglyMeasurable
  · refine Integrable.mono' ((hw.const_mul C).const_mul (M * L))
      (((hKc x hxb).mul hρA).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hAn t) (hKb x hxb t) (norm_nonneg _) (by positivity)
  · exact (hρA.smul hK'c).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    refine le_trans (lpf_smul_norm _ _) ?_
    exact mul_le_mul (hAn t) (hK'b z hz t) (norm_nonneg _) (by positivity)
  · exact (hw.const_mul C).const_mul (M * L)
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    exact (hKd z hz t).hasFDerivAt.mul_const (ρ t * (A t : ℂ))

set_option maxHeartbeats 1000000 in
theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (x : R2)
    (hx : x ∈ Dplus f) :
    ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤
      ∫ t, (‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) x‖ *
          ‖φ t‖ + ‖fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x‖ * ‖ψ t‖) * arcDen f t := by
  obtain ⟨r, hr, hball, C, hK⟩ := impedance_kernel_bounds f hf k hk a ha x hx
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  set L := Real.sqrt (1 + B ^ 2)
  have hA : ∀ t, 0 ≤ arcDen f t ∧ arcDen f t ≤ L := fun t => by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    unfold arcDen
    apply Real.sqrt_le_sqrt
    have := hB t
    nlinarith [abs_nonneg (deriv f t), sq_abs (deriv f t), abs_le.mp this]
  have hAc : Continuous (arcDen f) := by
    unfold arcDen; exact Real.continuous_sqrt.comp (continuous_const.add (hf.2.1.pow 2))
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mφ, hMφ⟩ := hφ.1.2
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1
  set Mφ' := max Mφ 0
  set Mψ' := max Mψ 0
  have hMφ' : ∀ t, ‖φ t‖ ≤ Mφ' := fun t => le_trans (hMφ t) (le_max_left _ _)
  have hMψ' : ∀ t, ‖ψ t‖ ≤ Mψ' := fun t => le_trans (hMψ t) (le_max_left _ _)
  have hzD : ∀ z ∈ Metric.ball x r, z ∈ Dplus f := fun z hz => hball (Metric.ball_subset_closedBall hz)
  have hreg := fun z hz => impedance_kernel_regularity_upper f hf k hk a ha z (hzD z hz)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let KD : R2 → ℝ → ℂ := fun z t => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)
  let KS : R2 → ℝ → ℂ := fun z t => Gimp k a 1 z (gpt f t)
  have hD := lpf_hasFDeriv KD φ (arcDen f) x r hr w hwi C0 Mφ' L hC0 (le_max_right _ _) hMφ' hA
    hφ.1.1 hAc (fun z hz => (hreg z hz).2.2.1) (hreg x hxb).2.2.2.2
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.1)
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.2.2)
    (fun z hz t => ((hreg z hz).1 t).2)
  have hS := lpf_hasFDeriv KS ψ (arcDen f) x r hr w hwi C0 Mψ' L hC0 (le_max_right _ _) hMψ' hA
    hψ.1 hAc (fun z hz => (hreg z hz).2.1) (hreg x hxb).2.2.2.1
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).1)
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.2.1)
    (fun z hz t => ((hreg z hz).1 t).1)
  have hsum : HasFDerivAt (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) _ x :=
    hD.add hS
  rw [hsum.fderiv]
  -- integrability of the pieces
  have hcD : Continuous fun t => fderiv ℝ (fun z => KD z t) x := (hreg x hxb).2.2.2.2
  have hcS : Continuous fun t => fderiv ℝ (fun z => KS z t) x := (hreg x hxb).2.2.2.1
  have hρAφ : Continuous fun t => φ t * (arcDen f t : ℂ) :=
    hφ.1.1.mul (Complex.continuous_ofReal.comp hAc)
  have hρAψ : Continuous fun t => ψ t * (arcDen f t : ℂ) :=
    hψ.1.mul (Complex.continuous_ofReal.comp hAc)
  have hbdD : ∀ t, ‖fderiv ℝ (fun z => KD z t) x‖ ≤ C0 * w t := fun t =>
    hCw t (hK x (Metric.ball_subset_closedBall hxb) t).2.2.2
  have hbdS : ∀ t, ‖fderiv ℝ (fun z => KS z t) x‖ ≤ C0 * w t := fun t =>
    hCw t (hK x (Metric.ball_subset_closedBall hxb) t).2.2.1
  have hiD : Integrable fun t => ‖fderiv ℝ (fun z => KD z t) x‖ * ‖φ t‖ * arcDen f t := by
    refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mφ' * L))
      ((((hcD.norm).mul hφ.1.1.norm).mul hAc).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by have := (hA t).1; positivity)]
    have := mul_le_mul (mul_le_mul (hbdD t) (hMφ' t) (norm_nonneg _) (by positivity [hw0 t]))
      (hA t).2 (hA t).1 (by positivity [hw0 t])
    nlinarith [hw0 t]
  have hiS : Integrable fun t => ‖fderiv ℝ (fun z => KS z t) x‖ * ‖ψ t‖ * arcDen f t := by
    refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mψ' * L))
      ((((hcS.norm).mul hψ.1.norm).mul hAc).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by have := (hA t).1; positivity)]
    have := mul_le_mul (mul_le_mul (hbdS t) (hMψ' t) (norm_nonneg _) (by positivity [hw0 t]))
      (hA t).2 (hA t).1 (by positivity [hw0 t])
    nlinarith [hw0 t]
  have hle : ∀ (ρ : ℝ → ℂ) (T : ℝ → (R2 →L[ℝ] ℂ)) (t : ℝ),
      ‖(ρ t * (arcDen f t : ℂ)) • T t‖ ≤ ‖T t‖ * ‖ρ t‖ * arcDen f t := fun ρ T t => by
    refine le_trans (lpf_smul_norm _ _) (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]; ring
  have hgD : Integrable fun t => (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => KD z t) x :=
    hiD.mono' ((hρAφ.smul hcD).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => hle φ (fun t => fderiv ℝ (fun z => KD z t) x) t)
  have hgS : Integrable fun t => (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => KS z t) x :=
    hiS.mono' ((hρAψ.smul hcS).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => hle ψ (fun t => fderiv ℝ (fun z => KS z t) x) t)
  calc _ ≤ ‖∫ t, (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => KD z t) x‖ +
        ‖∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => KS z t) x‖ := norm_add_le _ _
    _ ≤ (∫ t, ‖fderiv ℝ (fun z => KD z t) x‖ * ‖φ t‖ * arcDen f t) +
        ∫ t, ‖fderiv ℝ (fun z => KS z t) x‖ * ‖ψ t‖ * arcDen f t := by
        refine add_le_add ?_ ?_
        · exact le_trans (norm_integral_le_integral_norm _)
            (integral_mono hgD.norm hiD fun t => hle φ (fun t => fderiv ℝ (fun z => KD z t) x) t)
        · exact le_trans (norm_integral_le_integral_norm _)
            (integral_mono hgS.norm hiS fun t => hle ψ (fun t => fderiv ℝ (fun z => KS z t) x) t)
    _ = _ := by
        rw [← integral_add hiD hiS]
        congr 1; funext t; ring
