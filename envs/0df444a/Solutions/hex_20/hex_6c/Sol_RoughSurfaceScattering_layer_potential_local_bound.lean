-- Prove2me | solution 1 for RoughSurfaceScattering.layer_potential_local_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:05:45.849101+00:00
-- url     : https://prove2.me/submissions/c6d30a1e-4c6d-4f9c-9c29-c5b29c9a119f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
import Theorems.hex_42.hex_4c.Thm_RoughSurfaceScattering_layer_potential_fderiv_le

open MeasureTheory
open RoughSurfaceScattering

lemma lplb_int_bound (g : ℝ → ℂ) (w : ℝ → ℝ) (hw : Integrable w) (M : ℝ)
    (hg : ∀ t, ‖g t‖ ≤ M * w t) : ‖∫ t, g t‖ ≤ M * ∫ t, w t := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hw.const_mul M) (Filter.Eventually.of_forall hg)

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
      ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      ∀ x ∈ Metric.closedBall x0 r,
        ‖doubleLayer f k hm 1 φ x + singleLayer f k hm 1 ψ x‖ ≤
          C * (supNormGam φ + supNormGam ψ) ∧
        ‖fderiv ℝ (fun y => doubleLayer f k hm 1 φ y + singleLayer f k hm 1 ψ y) x‖ ≤
          C * (supNormGam φ + supNormGam ψ) := by
  obtain ⟨r, hr, hball, C, hK⟩ := impedance_kernel_bounds f hf k hk hm hhm x0 hx0
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x0 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  set W := ∫ t, w t
  set L := Real.sqrt (1 + B ^ 2)
  set C0 := max C 0
  have hL : ∀ t, arcDen f t ≤ L := fun t => by
    unfold arcDen
    apply Real.sqrt_le_sqrt
    have := hB t
    nlinarith [abs_nonneg (deriv f t), sq_abs (deriv f t), abs_le.mp this]
  have hA0 : ∀ t, 0 ≤ arcDen f t := fun t => Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨r, hr, hball, C0 * L * W, fun φ ψ hφ hψ x hx => ?_⟩
  have hbφ : BddAbove (Set.range fun s => ‖φ s‖) := by
    obtain ⟨M, hM⟩ := hφ.1.2; exact ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have hbψ : BddAbove (Set.range fun s => ‖ψ s‖) := by
    obtain ⟨M, hM⟩ := hψ.2.1; exact ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have hsφ : ∀ t, ‖φ t‖ ≤ supNormGam φ := fun t => le_ciSup hbφ t
  have hsψ : ∀ t, ‖ψ t‖ ≤ supNormGam ψ := fun t => le_ciSup hbψ t
  have hsφ0 : 0 ≤ supNormGam φ := le_trans (norm_nonneg _) (hsφ 0)
  have hsψ0 : 0 ≤ supNormGam ψ := le_trans (norm_nonneg _) (hsψ 0)
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  have hC0 : 0 ≤ C0 := le_max_right _ _
  -- generic pointwise estimate
  have hpt : ∀ (K : ℝ → ℂ) (χ : ℝ → ℂ) (sχ : ℝ), (∀ t, ‖K t‖ ≤ C0 * w t) → (∀ t, ‖χ t‖ ≤ sχ) →
      ∀ t, ‖K t * χ t * (arcDen f t : ℂ)‖ ≤ (C0 * sχ * L) * w t := by
    intro K χ sχ hK hχ t
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA0 t)]
    have h1 := hK t; have h2 := hχ t; have h3 := hL t
    have : ‖K t‖ * ‖χ t‖ * arcDen f t ≤ (C0 * w t) * sχ * L :=
      mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity [hw0 t])) h3 (hA0 t)
        (by have := hw0 t; have := le_trans (norm_nonneg _) h2; positivity)
    linarith [this]
  have hDL : ‖doubleLayer f k hm 1 φ x‖ ≤ (C0 * supNormGam φ * L) * W :=
    lplb_int_bound _ w hwi _ (hpt _ φ _ (fun t => hCw t (hK x hx t).2.1) hsφ)
  have hSL : ‖singleLayer f k hm 1 ψ x‖ ≤ (C0 * supNormGam ψ * L) * W :=
    lplb_int_bound _ w hwi _ (hpt _ ψ _ (fun t => hCw t (hK x hx t).1) hsψ)
  have hW0 : 0 ≤ W := integral_nonneg hw0
  constructor
  · calc ‖doubleLayer f k hm 1 φ x + singleLayer f k hm 1 ψ x‖
        ≤ ‖doubleLayer f k hm 1 φ x‖ + ‖singleLayer f k hm 1 ψ x‖ := norm_add_le _ _
      _ ≤ (C0 * supNormGam φ * L) * W + (C0 * supNormGam ψ * L) * W := add_le_add hDL hSL
      _ = C0 * L * W * (supNormGam φ + supNormGam ψ) := by ring
  · refine le_trans (layer_potential_fderiv_le f hf k hk α hα0 hα1 hm hhm φ ψ hφ hψ x (hball hx)) ?_
    have hmono : ∫ t, (‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k hm 1 z y) (gpt f t)
          (normalUp f t)) x‖ * ‖φ t‖ + ‖fderiv ℝ (fun z => Gimp k hm 1 z (gpt f t)) x‖ * ‖ψ t‖) *
          arcDen f t ≤ ∫ t, (C0 * L * (supNormGam φ + supNormGam ψ)) * w t := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity [hA0 t])
        (hwi.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
      have k3 := hCw t (hK x hx t).2.2.2
      have k4 := hCw t (hK x hx t).2.2.1
      have e1 := mul_le_mul k3 (hsφ t) (norm_nonneg _) (by positivity [hw0 t])
      have e2 := mul_le_mul k4 (hsψ t) (norm_nonneg _) (by positivity [hw0 t])
      have e3 : (‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k hm 1 z y) (gpt f t)
          (normalUp f t)) x‖ * ‖φ t‖ + ‖fderiv ℝ (fun z => Gimp k hm 1 z (gpt f t)) x‖ * ‖ψ t‖) ≤
          C0 * w t * (supNormGam φ + supNormGam ψ) := by nlinarith
      calc _ ≤ (C0 * w t * (supNormGam φ + supNormGam ψ)) * L :=
            mul_le_mul e3 (hL t) (hA0 t) (by positivity [hw0 t])
        _ = _ := by ring
    rw [integral_const_mul] at hmono
    linarith [hmono]
