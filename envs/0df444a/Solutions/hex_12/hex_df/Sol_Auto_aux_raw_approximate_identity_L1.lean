-- Prove2me | solution 1 for Auto.aux_raw_approximate_identity_L1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:06:53.891442+00:00
-- url     : https://prove2.me/submissions/f51f4a0f-8c8f-467e-a0b0-d5a85a057caf

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_1d.hex_eb.Thm_Auto_aux_sd_integrable_shear_difference
public import Theorems.hex_ed.hex_ba.Thm_Auto_aux_scaled_convolution_eq_shear
public import Theorems.hex_c0.hex_de.Thm_Auto_aux_realConvolution_swap
public import Theorems.hex_15.hex_13.Thm_Auto_aux_sd_translation_difference_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (htrans : Tendsto (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖)
      (nhds 0) (nhds 0)) :
    Tendsto (fun t : ℝ => ∫ x : ℝ,
      |aux_realConvolution f (aux_realRescaled t psi) x - f x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let B : ℝ → ℝ := fun y => (2 * ∫ x : ℝ, ‖f x‖) * |psi y|
  have hB : Integrable B := by
    exact hpsi.norm.const_mul _
  have hmeas : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (fun y : ℝ => ∫ x : ℝ,
        ‖psi y * (f (x - t * y) - f x)‖) := by
    filter_upwards [] with t
    have hintegrable :=
      (aux_sd_integrable_shear_difference f psi hf hfm hpsi hpsim t).integral_norm_prod_right
    exact hintegrable.aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ᵐ y : ℝ,
      ‖∫ x : ℝ, ‖psi y * (f (x - t * y) - f x)‖‖ ≤ B y := by
    filter_upwards [] with t
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hnorm : (fun x : ℝ => ‖psi y * (f (x - t * y) - f x)‖) =
        fun x : ℝ => ‖psi y‖ * ‖f (x - t * y) - f x‖ := by
      funext x
      exact norm_mul _ _
    rw [hnorm]
    rw [integral_const_mul]
    calc
      ‖psi y‖ * (∫ x : ℝ, ‖f (x - t * y) - f x‖) ≤
          ‖psi y‖ * (2 * ∫ x : ℝ, ‖f x‖) := by
        exact mul_le_mul_of_nonneg_left (aux_sd_translation_difference_bound f hf _) (norm_nonneg _)
      _ = B y := by
        dsimp [B]
        ring
  have hlim : ∀ᵐ y : ℝ, Tendsto (fun t : ℝ => ∫ x : ℝ,
      ‖psi y * (f (x - t * y) - f x)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    filter_upwards [] with y
    have ht : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun t : ℝ => t * y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ht.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => y) (nhdsWithin 0 (Set.Ioi 0)) (nhds y))
    have hmul : Tendsto (fun t : ℝ => ‖psi y‖ *
        ∫ x : ℝ, ‖f (x - t * y) - f x‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖psi y‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖psi y‖)).mul (htrans.comp harg))
    simpa only [norm_mul, integral_const_mul] using hmul
  have houter : Tendsto (fun t : ℝ => ∫ y : ℝ, ∫ x : ℝ,
      ‖psi y * (f (x - t * y) - f x)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence B hmeas
      hbound hB hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) houter
  · filter_upwards [] with t
    exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hD : Integrable (fun z : ℝ × ℝ =>
        psi z.2 * (f (z.1 - t * z.2) - f z.1)) :=
      aux_sd_integrable_shear_difference f psi hf hfm hpsi hpsim t
    have hleft : Integrable (fun x : ℝ =>
        |aux_realConvolution f (aux_realRescaled t psi) x - f x|) := by
      have hslice : Integrable (fun x : ℝ => ∫ y : ℝ,
          psi y * (f (x - t * y) - f x)) := by
        simpa only [Measure.volume_eq_prod] using hD.integral_prod_left
      convert hslice.norm using 1
      funext x
      rw [aux_realConvolution_swap]
      rw [aux_scaled_convolution_eq_shear f psi hf hfm hpsi hpsim C hC hmass t ht x]
      simp only [Real.norm_eq_abs]
    have hright : Integrable (fun x : ℝ => ∫ y : ℝ,
        ‖psi y * (f (x - t * y) - f x)‖) := by
      simpa only [Measure.volume_eq_prod] using hD.integral_norm_prod_left
    calc
      (∫ x : ℝ, |aux_realConvolution f (aux_realRescaled t psi) x - f x|) ≤
          ∫ x : ℝ, ∫ y : ℝ, ‖psi y * (f (x - t * y) - f x)‖ := by
        apply integral_mono hleft hright
        intro x
        dsimp
        rw [aux_realConvolution_swap]
        rw [← Real.norm_eq_abs,
          aux_scaled_convolution_eq_shear f psi hf hfm hpsi hpsim C hC hmass t ht x]
        exact norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, ∫ x : ℝ, ‖psi y * (f (x - t * y) - f x)‖ := by
        let D : ℝ → ℝ → ℝ := fun x y => ‖psi y * (f (x - t * y) - f x)‖
        simpa only [D, Function.uncurry, Measure.volume_eq_prod] using
          (integral_integral_swap hD.norm)
end Auto
