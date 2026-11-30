-- Prove2me | solution 1 for Auto.meanValueBumpEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:52.185137+00:00
-- url     : https://prove2.me/submissions/220dcc81-7a13-4638-bd53-7db882fb929e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_02.hex_0c.Thm_Auto_aux_fourierInv_translate_sub
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_b0.hex_c4.Thm_Auto_aux_fourierPhase_contDiff
public import Theorems.hex_c2.hex_d4.Thm_Auto_aux_scaledIteratedDeriv_le_maxUpTo
public import Theorems.hex_22.hex_a1.Thm_Auto_aux_smoothDecay2_pointwise
public import Theorems.hex_28.hex_eb.Thm_Auto_aux_small_modulated_inverse_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (rho rhoHat : ℝ → ℂ)
    (_hrhoW0 : MemW0 rho) (hrhoInv : rho = FourierTransformInv.fourierInv rhoHat)
    (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1) (hrhoHat : ContDiff ℝ N rhoHat)
    (x y : ℝ) :
    ‖rho (x + y) - rho x‖ ≤
      C_meanValueBumpEstimate N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N *
        min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
  have hrhoHatSupport : HasCompactSupport rhoHat :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  let P : ℝ := aux_maxUpTo
    (fun nu => (2 * Real.pi)⁻¹ ^ nu *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N
  let a : ℝ := 2 * Real.pi * |y|
  let V : ℝ := (volume (tsupport rhoHat)).toReal
  let R : ℝ := bracketBump (x + y) ^ N + bracketBump x ^ N
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hP : 0 ≤ P := by
    have hzero := aux_scaledIteratedDeriv_le_maxUpTo N 0 rhoHat hrhoHat
      hrhoHatSupport zero_le 0
    have hzero' : ‖rhoHat 0‖ ≤ P := by
      simpa only [P, pow_zero, one_mul, iteratedDeriv_zero] using hzero
    exact (norm_nonneg (rhoHat 0)).trans hzero'
  have hbracketNonneg (z : ℝ) : 0 ≤ bracketBump z := by
    rw [bracketBump]
    positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (pow_nonneg (hbracketNonneg (x + y)) N)
      (pow_nonneg (hbracketNonneg x) N)
  have hmeasure : volume (tsupport rhoHat) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hsupp
  have hIccFinite : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    norm_num
  have hV : V ≤ 2 := by
    dsimp [V]
    calc
      (volume (tsupport rhoHat)).toReal ≤ (volume (Set.Icc (-1 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono hIccFinite hmeasure
      _ = 2 := by
        rw [Real.volume_Icc]
        norm_num
  have hVnonneg : 0 ≤ V := by
    dsimp [V]
    exact ENNReal.toReal_nonneg
  have hrhoHatInt : Integrable rhoHat :=
    hrhoHat.continuous.integrable_of_hasCompactSupport hrhoHatSupport
  let g : ℝ → ℂ := fun u => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)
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
  let Vg : ℝ := (volume (tsupport g)).toReal
  have hmeasureg : volume (tsupport g) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hgsupp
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
  have hdiff : rho (x + y) - rho x = FourierTransformInv.fourierInv
      (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) x := by
    rw [hrhoInv]
    simpa only [g] using aux_fourierInv_translate_sub rhoHat hrhoHatInt x y
  have hrhoDecay := aux_smoothDecay2_pointwise N hN rhoHat hrhoHat hrhoHatSupport
  have hRhoProfile :
      max (sSup (Set.range fun xi : ℝ => ‖rhoHat xi‖))
        ((2 * Real.pi)⁻¹ ^ N *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N rhoHat xi‖)) ≤ P := by
    apply max_le
    · have hzero := aux_le_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖))
        (show 0 ≤ N from zero_le)
      simpa only [P, pow_zero, one_mul, iteratedDeriv_zero] using hzero
    · simpa only [P] using aux_le_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖))
        (show N ≤ N from le_rfl)
  have hCpow : (2 : ℝ) ^ (N + 1) ≤ C_meanValueBumpEstimate N := by
    rw [C_meanValueBumpEstimate]
    calc
      (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by
        rw [pow_succ]
      _ ≤ (2 : ℝ) ^ N * max 2 ((1 + (2 * Real.pi)⁻¹) ^ N) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  change ‖rho (x + y) - rho x‖ ≤ C_meanValueBumpEstimate N * P * min 1 a * R
  by_cases hlarge : 1 ≤ a
  · have hleft : ‖FourierTransformInv.fourierInv rhoHat (x + y)‖ ≤
        (2 : ℝ) ^ N * P * V * bracketBump (x + y) ^ N := by
      calc
        ‖FourierTransformInv.fourierInv rhoHat (x + y)‖ ≤
            (2 : ℝ) ^ N *
              max (sSup (Set.range fun xi : ℝ => ‖rhoHat xi‖))
                ((2 * Real.pi)⁻¹ ^ N *
                  sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N rhoHat xi‖)) *
              V * bracketBump (x + y) ^ N := by
          simpa only [C_smoothDecay2, V] using hrhoDecay (x + y)
        _ = ((2 : ℝ) ^ N * V * bracketBump (x + y) ^ N) *
              max (sSup (Set.range fun xi : ℝ => ‖rhoHat xi‖))
                ((2 * Real.pi)⁻¹ ^ N *
                  sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N rhoHat xi‖)) := by ring
        _ ≤ ((2 : ℝ) ^ N * V * bracketBump (x + y) ^ N) * P :=
          mul_le_mul_of_nonneg_left hRhoProfile
            (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hVnonneg)
              (pow_nonneg (hbracketNonneg (x + y)) N))
        _ = (2 : ℝ) ^ N * P * V * bracketBump (x + y) ^ N := by ring
    have hright : ‖FourierTransformInv.fourierInv rhoHat x‖ ≤
        (2 : ℝ) ^ N * P * V * bracketBump x ^ N := by
      calc
        ‖FourierTransformInv.fourierInv rhoHat x‖ ≤
            (2 : ℝ) ^ N *
              max (sSup (Set.range fun xi : ℝ => ‖rhoHat xi‖))
                ((2 * Real.pi)⁻¹ ^ N *
                  sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N rhoHat xi‖)) *
              V * bracketBump x ^ N := by
          simpa only [C_smoothDecay2, V] using hrhoDecay x
        _ = ((2 : ℝ) ^ N * V * bracketBump x ^ N) *
              max (sSup (Set.range fun xi : ℝ => ‖rhoHat xi‖))
                ((2 * Real.pi)⁻¹ ^ N *
                  sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N rhoHat xi‖)) := by ring
        _ ≤ ((2 : ℝ) ^ N * V * bracketBump x ^ N) * P :=
          mul_le_mul_of_nonneg_left hRhoProfile
            (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) N) hVnonneg)
              (pow_nonneg (hbracketNonneg x) N))
        _ = (2 : ℝ) ^ N * P * V * bracketBump x ^ N := by ring
    have hsum :
        ‖FourierTransformInv.fourierInv rhoHat (x + y) -
            FourierTransformInv.fourierInv rhoHat x‖ ≤
          (2 : ℝ) ^ (N + 1) * P * R := by
      calc
        ‖FourierTransformInv.fourierInv rhoHat (x + y) -
            FourierTransformInv.fourierInv rhoHat x‖ ≤
            ‖FourierTransformInv.fourierInv rhoHat (x + y)‖ +
              ‖FourierTransformInv.fourierInv rhoHat x‖ := norm_sub_le _ _
        _ ≤ (2 : ℝ) ^ N * P * V * bracketBump (x + y) ^ N +
              (2 : ℝ) ^ N * P * V * bracketBump x ^ N :=
          add_le_add hleft hright
        _ = ((2 : ℝ) ^ N * P) * V * R := by
          dsimp [R]
          ring
        _ ≤ ((2 : ℝ) ^ N * P) * 2 * R := by
          apply mul_le_mul_of_nonneg_right
          · apply mul_le_mul_of_nonneg_left hV
            positivity
          · exact hR
        _ = (2 : ℝ) ^ (N + 1) * P * R := by
          rw [pow_succ]
          ring
    rw [min_eq_left hlarge]
    calc
      ‖rho (x + y) - rho x‖ =
          ‖FourierTransformInv.fourierInv rhoHat (x + y) -
            FourierTransformInv.fourierInv rhoHat x‖ := by rw [hrhoInv]
      _ ≤ (2 : ℝ) ^ (N + 1) * P * R := hsum
      _ ≤ C_meanValueBumpEstimate N * P * R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpow hP) hR
      _ = C_meanValueBumpEstimate N * P * 1 * R := by ring
  · have hsmall : a ≤ 1 := le_of_not_ge hlarge
    have hsmallNeg : 2 * Real.pi * |-y| ≤ 1 := by
      simpa only [abs_neg] using hsmall
    have hboundx := aux_small_modulated_inverse_bound N hN rhoHat hsupp hrhoHat x y
      (by simpa only [a] using hsmall)
    have hboundxy := aux_small_modulated_inverse_bound N hN rhoHat hsupp hrhoHat (x + y) (-y)
      hsmallNeg
    have hdiffNeg : rho x - rho (x + y) = FourierTransformInv.fourierInv
        (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * (-y))).1 - 1)) (x + y) := by
      rw [hrhoInv]
      simpa only [add_neg_cancel_right] using
        aux_fourierInv_translate_sub rhoHat hrhoHatInt (x + y) (-y)
    have hnormx : ‖rho (x + y) - rho x‖ ≤
        (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
          bracketBump x ^ N := by
      calc
        ‖rho (x + y) - rho x‖ = ‖FourierTransformInv.fourierInv
            (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) x‖ :=
          congrArg norm hdiff
        _ ≤ (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
            bracketBump x ^ N := by
          simpa only [P, a] using hboundx
    have hnormxy : ‖rho (x + y) - rho x‖ ≤
        (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
          bracketBump (x + y) ^ N := by
      calc
        ‖rho (x + y) - rho x‖ = ‖-(rho x - rho (x + y))‖ := by
          congr 1
          ring
        _ = ‖rho x - rho (x + y)‖ := norm_neg _
        _ = ‖FourierTransformInv.fourierInv
            (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * (-y))).1 - 1)) (x + y)‖ :=
          congrArg norm hdiffNeg
        _ ≤ (2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
            bracketBump (x + y) ^ N := by
          simpa only [P, a, abs_neg] using hboundxy
    have haverage : ‖rho (x + y) - rho x‖ ≤
        (2 : ℝ) ^ N * (1 + (2 * Real.pi)⁻¹) ^ N * P * a * R := by
      calc
        ‖rho (x + y) - rho x‖ =
            (‖rho (x + y) - rho x‖ + ‖rho (x + y) - rho x‖) / 2 := by ring
        _ ≤ (((2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
              bracketBump x ^ N) +
            ((2 : ℝ) ^ (N + 1) * (1 + (2 * Real.pi)⁻¹) ^ N * P * a *
              bracketBump (x + y) ^ N)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hnormx hnormxy) (by norm_num)
        _ = (2 : ℝ) ^ N * (1 + (2 * Real.pi)⁻¹) ^ N * P * a * R := by
          dsimp [R]
          rw [pow_succ]
          ring
    have hDle : (1 + (2 * Real.pi)⁻¹) ^ N ≤
        max 2 ((1 + (2 * Real.pi)⁻¹) ^ N) := le_max_right _ _
    have htail : 0 ≤ (2 : ℝ) ^ N * P * a * R := by positivity
    rw [min_eq_right hsmall]
    calc
      ‖rho (x + y) - rho x‖ ≤
          (2 : ℝ) ^ N * (1 + (2 * Real.pi)⁻¹) ^ N * P * a * R := haverage
      _ = ((2 : ℝ) ^ N * P * a * R) * (1 + (2 * Real.pi)⁻¹) ^ N := by ring
      _ ≤ ((2 : ℝ) ^ N * P * a * R) * max 2 ((1 + (2 * Real.pi)⁻¹) ^ N) :=
        mul_le_mul_of_nonneg_left hDle htail
      _ = C_meanValueBumpEstimate N * P * a * R := by
        rw [C_meanValueBumpEstimate]
        ring
end Auto
