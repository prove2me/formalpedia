-- Prove2me | solution 1 for Auto.aux_fourierReal_nMultiplierRho_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:01.412921+00:00
-- url     : https://prove2.me/submissions/a44a9ced-6165-49f5-8a7d-48662c442b60

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
public import Theorems.hex_bc.hex_2c.Thm_Auto_aux_fourierReal_re_fourScaleGaussianRho

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        (nMultiplierFourScaleExponent γ) u := by
  let r : ℤ := j - (geometricDelta γ : ℤ) - 1
  let h : ℤ := ι.1.1
  let a : ℤ → ℝ := γ.scales i 1
  have hpow : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  have hmuMinus : 0 < (2 : ℝ) ^ h * a r :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 r).1
  have hmuPlus : 0 < (2 : ℝ) ^ h * a (r + 1) :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 (r + 1)).1
  have hlambdaPlus : 0 < (2 : ℝ) ^ (h + 1) * a r :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 r).1
  have hscales :
      2 * ((2 : ℝ) ^ h * a r) ≤ 2 * ((2 : ℝ) ^ h * a r) ∧
        2 * ((2 : ℝ) ^ h * a r) ≤ (2 : ℝ) ^ (h + 1) * a r ∧
          (2 : ℝ) ^ (h + 1) * a r ≤ (2 : ℝ) ^ h * a (r + 1) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [hpow]
      apply le_of_eq
      ring
    · calc
        (2 : ℝ) ^ (h + 1) * a r = (2 : ℝ) ^ h * (2 * a r) := by rw [hpow]; ring
        _ ≤ (2 : ℝ) ^ h * a (r + 1) :=
          mul_le_mul_of_nonneg_left (γ.scales_spaced i 1 r).2 (by positivity)
  have hraw := aux_fourierReal_re_fourScaleGaussianRho
    hmuMinus hmuPlus hmuMinus hlambdaPlus hscales
    (nMultiplierFourScaleExponent_memIco γ) u
  have hnotpositive : ¬ 0 < ι.1.1 := not_lt_of_ge hnegative.le
  have hrepr : nMultiplierRhoComplex γ hkn ι i j =
      fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        (nMultiplierFourScaleExponent γ) := by
    simp [nMultiplierRhoComplex, hzero, hnotpositive]
  change aux_fourierReal (fun x => (nMultiplierRhoComplex γ hkn ι i j x).re) u = _
  rw [hrepr]
  simpa [r, h, a] using hraw
end Auto
