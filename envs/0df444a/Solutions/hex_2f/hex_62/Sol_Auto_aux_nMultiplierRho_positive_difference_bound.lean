-- Prove2me | solution 1 for Auto.aux_nMultiplierRho_positive_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:59.490253+00:00
-- url     : https://prove2.me/submissions/46c6e2f7-2869-40c5-b269-3315f08d0c5f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
public import Theorems.hex_75.hex_a2.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_one
public import Theorems.hex_42.hex_dc.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_two
public import Theorems.hex_0d.hex_28.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_zero
public import Theorems.hex_bd.hex_6b.Thm_Auto_meanFourScaleGaussianKernel
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1)
    (x y : ℝ) :
    |nMultiplierRho γ hkn ι i j (x + y) - nMultiplierRho γ hkn ι i j x| ≤
      C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
        min 1 (2 * Real.pi *
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))⁻¹) * |y|) *
          (scaledBracketBump 2
            ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ))) (x + y) +
            scaledBracketBump 2
              ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ))) x) := by
  let r : ℤ := j + (geometricDelta γ : ℤ)
  let h : ℤ := ι.1.1
  let a : ℤ → ℝ := γ.scales i 1
  let muMinus : ℝ := (2 : ℝ) ^ h * a (r - 1)
  let muPlus : ℝ := (2 : ℝ) ^ h * a r
  let lamMinus : ℝ := (2 : ℝ) ^ (h - 1) * a r
  let lamPlus : ℝ := (2 : ℝ) ^ h * a r
  have hnu : nMultiplierFourScaleExponent γ ∈ Set.Ico (-1 : ℝ) 0 :=
    nMultiplierFourScaleExponent_memIco γ
  have hpow : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
    rw [show h = (h - 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
    ring_nf
  have hmuMinus : 0 < muMinus := by
    dsimp [muMinus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hmuPlus : 0 < muPlus := by
    dsimp [muPlus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hlamMinus : 0 < lamMinus := by
    dsimp [lamMinus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hlamPlus : 0 < lamPlus := by
    dsimp [lamPlus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hscales : 2 * muMinus ≤ 2 * lamMinus ∧ 2 * lamMinus ≤ lamPlus ∧
      lamPlus ≤ muPlus := by
    refine ⟨?_, ?_, le_rfl⟩
    · dsimp [muMinus, lamMinus, a]
      calc
        2 * ((2 : ℝ) ^ h * γ.scales i 1 (r - 1)) =
            (2 * (2 : ℝ) ^ (h - 1)) * (2 * γ.scales i 1 (r - 1)) := by
              rw [hpow]
              ring
        _ ≤ (2 * (2 : ℝ) ^ (h - 1)) * γ.scales i 1 r :=
          mul_le_mul_of_nonneg_left (by
            simpa only [sub_add_cancel] using (γ.scales_spaced i 1 (r - 1)).2) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (h - 1) * γ.scales i 1 r) := by ring
    · dsimp [lamMinus, lamPlus]
      apply le_of_eq
      calc
        2 * ((2 : ℝ) ^ (h - 1) * γ.scales i 1 r) =
            (2 * (2 : ℝ) ^ (h - 1)) * γ.scales i 1 r := by ring
        _ = (2 : ℝ) ^ h * γ.scales i 1 r := by rw [hpow]
  have hlamEq : lamPlus = 2 * lamMinus := by
    dsimp [lamPlus, lamMinus]
    rw [hpow]
    ring
  have hmean := meanFourScaleGaussianKernel ((2 : ℝ) ^ 18) 2 (by norm_num)
    (fun z : ℝ => (standardBump z : ℂ))
    (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
    aux_standardBumpComplex_memW0 rfl (by positivity)
    (closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc)
    (standardBumpProperties_fourierShape).2.2
    (aux_standardBumpComplex_fourier_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    (by
      intro m hm z
      interval_cases m
      · exact (aux_standardBump_fourier_iteratedDeriv_le_zero z).trans (by norm_num)
      · exact (aux_standardBump_fourier_iteratedDeriv_le_one z).trans (by norm_num)
      · exact aux_standardBump_fourier_iteratedDeriv_le_two z)
    muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ)
    hmuMinus hmuPlus hlamMinus hlamPlus hscales hlamEq hnu
  have hcomplex := hmean.2 x y
  have hreal :
      |(fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) (x + y)).re -
        (fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x).re| ≤
        (2 : ℝ) ^ 18 * C_meanFourScaleGaussianKernel 2 *
          min 1 (2 * Real.pi * lamPlus⁻¹ * |y|) *
            (scaledBracketBump 2 lamPlus (x + y) + scaledBracketBump 2 lamPlus x) := by
    calc
      |(fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) (x + y)).re -
        (fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x).re| =
          |(fourScaleGaussianRho
            (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
            muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) (x + y) -
            fourScaleGaussianRho
              (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
              muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x).re| := by
          simp
      _ ≤ ‖fourScaleGaussianRho
          (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
          muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) (x + y) -
          fourScaleGaussianRho
            (FourierTransform.fourier (fun z : ℝ => (standardBump z : ℂ)))
            muMinus muPlus lamMinus lamPlus (nMultiplierFourScaleExponent γ) x‖ :=
        Complex.abs_re_le_norm _
      _ ≤ _ := hcomplex
  have hC : (2 : ℝ) ^ 18 = C_standardBumpPropertiesTilde 0 2 := by
    norm_num [C_standardBumpPropertiesTilde]
  rw [← hC]
  simpa [r, h, a, muMinus, muPlus, lamMinus, lamPlus,
    nMultiplierRho, nMultiplierRhoComplex, hzero, hpositive]
    using hreal
end Auto
