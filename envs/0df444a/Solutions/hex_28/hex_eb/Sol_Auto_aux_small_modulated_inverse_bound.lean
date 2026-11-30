-- Prove2me | solution 1 for Auto.aux_small_modulated_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:40.541784+00:00
-- url     : https://prove2.me/submissions/30025a69-620f-48af-a48c-ecfdaff70a00

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_c4.Thm_Auto_aux_fourierPhase_contDiff
public import Theorems.hex_c2.hex_d4.Thm_Auto_aux_scaledIteratedDeriv_le_maxUpTo
public import Theorems.hex_e8.hex_90.Thm_Auto_aux_modulated_profile_le
public import Theorems.hex_22.hex_a1.Thm_Auto_aux_smoothDecay2_pointwise

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N)
    (rhoHat : ℝ → ℂ) (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1)
    (hrhoHat : ContDiff ℝ N rhoHat) (z y : ℝ)
    (hsmall : 2 * Real.pi * |y| ≤ 1) :
    ‖FourierTransformInv.fourierInv
        (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) z‖ ≤
      (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N *
        (2 * Real.pi * |y|) * bracketBump z ^ N := by
  have hrhoHatSupport : HasCompactSupport rhoHat :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  let P : ℝ := aux_maxUpTo
    (fun nu => (2 * Real.pi)⁻¹ ^ nu *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N
  let a : ℝ := 2 * Real.pi * |y|
  let g : ℝ → ℂ := fun u => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)
  let Q : ℝ := max
    (sSup (Set.range fun xi : ℝ => ‖g xi‖))
    ((2 * Real.pi)⁻¹ ^ N *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖))
  let Vg : ℝ := (volume (tsupport g)).toReal
  have hP : 0 ≤ P := by
    have hzero := aux_scaledIteratedDeriv_le_maxUpTo N 0 rhoHat hrhoHat
      hrhoHatSupport zero_le 0
    have hzero' : ‖rhoHat 0‖ ≤ P := by
      simpa only [P, pow_zero, one_mul, iteratedDeriv_zero] using hzero
    exact (norm_nonneg (rhoHat 0)).trans hzero'
  have hgCont : ContDiff ℝ N g := by
    change ContDiff ℝ N
      (rhoHat * fun u : ℝ => (Real.fourierChar (u * y)).1 - 1)
    exact hrhoHat.mul ((aux_fourierPhase_contDiff N y).sub contDiff_const)
  have hgSupport : HasCompactSupport g := by
    change HasCompactSupport
      (rhoHat * fun u : ℝ => (Real.fourierChar (u * y)).1 - 1)
    exact hrhoHatSupport.mul_right
  have hgsupp : tsupport g ⊆ Set.Icc (-1) 1 := by
    change tsupport (rhoHat * fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) ⊆
      Set.Icc (-1) 1
    exact tsupport_mul_subset_left.trans hsupp
  have hmeasureg : volume (tsupport g) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hgsupp
  have hIccFinite : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    norm_num
  have hVg : Vg ≤ 2 := by
    dsimp [Vg]
    calc
      (volume (tsupport g)).toReal ≤ (volume (Set.Icc (-1 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono hIccFinite hmeasureg
      _ = 2 := by
        rw [Real.volume_Icc]
        norm_num
  have hVgnonneg : 0 ≤ Vg := by
    dsimp [Vg]
    exact ENNReal.toReal_nonneg
  have hQ : Q ≤ (1 + (2 * Real.pi)⁻¹) ^ N * P * a := by
    simpa only [Q, g, P, a] using
      aux_modulated_profile_le N rhoHat hrhoHat hrhoHatSupport hsupp y hsmall
  have hgDecay : ‖FourierTransformInv.fourierInv g z‖ ≤
      (2 : ℝ) ^ N * Q * Vg * bracketBump z ^ N := by
    simpa only [C_smoothDecay2, Q, Vg] using
      aux_smoothDecay2_pointwise N hN g hgCont hgSupport z
  have hbracket : 0 ≤ bracketBump z ^ N := by
    rw [bracketBump]
    positivity
  have hfactor : 0 ≤ (2 : ℝ) ^ N * Vg * bracketBump z ^ N :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hVgnonneg) hbracket
  change ‖FourierTransformInv.fourierInv g z‖ ≤
    (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a * bracketBump z ^ N
  calc
    ‖FourierTransformInv.fourierInv g z‖ ≤
        (2 : ℝ) ^ N * Q * Vg * bracketBump z ^ N := hgDecay
    _ = ((2 : ℝ) ^ N * Vg * bracketBump z ^ N) * Q := by ring
    _ ≤ ((2 : ℝ) ^ N * Vg * bracketBump z ^ N) *
          ((1 + (2 * Real.pi)⁻¹) ^ N * P * a) :=
      mul_le_mul_of_nonneg_left hQ hfactor
    _ = ((2 : ℝ) ^ N * ((1 + (2 * Real.pi)⁻¹) ^ N * P * a)) * Vg *
          bracketBump z ^ N := by ring
    _ ≤ ((2 : ℝ) ^ N * ((1 + (2 * Real.pi)⁻¹) ^ N * P * a)) * 2 *
          bracketBump z ^ N := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_left hVg
        positivity
      · exact hbracket
    _ = (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
          bracketBump z ^ N := by
      rw [pow_succ]
      ring
end Auto
