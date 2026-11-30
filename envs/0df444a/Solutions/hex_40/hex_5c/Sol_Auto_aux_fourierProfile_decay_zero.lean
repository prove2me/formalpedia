-- Prove2me | solution 1 for Auto.aux_fourierProfile_decay_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:21.748656+00:00
-- url     : https://prove2.me/submissions/ec862693-3ea6-4d39-8823-d5a20dfdd90b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
public import Theorems.hex_a6.hex_74.Thm_Auto_aux_integralNorm_le_bound_mul_measure_of_support_subset

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1)
    (hprofile : ∀ xi : ℝ, ‖g xi‖ ≤ B) (x : ℝ) :
    ‖FourierTransformInv.fourierInv g x‖ ≤
      (2 : ℝ) ^ (0 + 2) * B * bracketBump x ^ (0 : ℕ) := by
  let V : ℝ := (volume (tsupport g)).toReal
  have hcompact : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hmeasureFin : volume (tsupport g) < ⊤ :=
    hcompact.isCompact.measure_lt_top
  have hmeasure : volume (tsupport g) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hsupp
  have hIccFinite : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    norm_num
  have hV : V ≤ 2 := by
    dsimp [V]
    calc
      (volume (tsupport g)).toReal ≤ (volume (Set.Icc (-1 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono hIccFinite hmeasure
      _ = 2 := by
        rw [Real.volume_Icc]
        norm_num
  have hL1 : (∫ xi : ℝ, ‖g xi‖) ≤ B * V := by
    exact aux_integralNorm_le_bound_mul_measure_of_support_subset
      (subset_tsupport g) hmeasureFin hprofile
  calc
    ‖FourierTransformInv.fourierInv g x‖ ≤ ∫ xi : ℝ, ‖g xi‖ :=
      aux_norm_inverseFourier_le_integral_norm g x
    _ ≤ B * V := hL1
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hV hB
    _ ≤ (2 : ℝ) ^ (0 + 2) * B * bracketBump x ^ (0 : ℕ) := by
      simp [bracketBump]
      linarith
end Auto
