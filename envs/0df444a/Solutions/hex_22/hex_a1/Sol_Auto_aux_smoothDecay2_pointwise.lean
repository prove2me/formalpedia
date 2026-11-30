-- Prove2me | solution 1 for Auto.aux_smoothDecay2_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:15.489056+00:00
-- url     : https://prove2.me/submissions/ed9522a5-dedd-45fd-b081-0ce100739407

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d2.hex_8f.Thm_Auto_aux_hasCompactSupport_iteratedDeriv
public import Theorems.hex_a4.hex_ab.Thm_Auto_aux_integrable_iteratedDeriv_of_contDiff_compactSupport
public import Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
public import Theorems.hex_6a.hex_0d.Thm_Auto_aux_inverseFourier_iteratedDeriv_decay
public import Theorems.hex_c7.hex_6d.Thm_Auto_min_and_bracket
public import Theorems.hex_a6.hex_74.Thm_Auto_aux_integralNorm_le_bound_mul_measure_of_support_subset
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta) :
    ∀ x : ℝ, ‖FourierTransformInv.fourierInv zeta x‖ ≤
      C_smoothDecay2 N *
        max (sSup (Set.range fun xi : ℝ => ‖zeta xi‖))
          ((2 * Real.pi)⁻¹ ^ N *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N zeta xi‖)) *
        (volume (tsupport zeta)).toReal * bracketBump x ^ N := by
  have hzetaInt : ∀ n : ℕ, n ≤ N → Integrable (iteratedDeriv n zeta) :=
    fun n hn => aux_integrable_iteratedDeriv_of_contDiff_compactSupport N n zeta hzeta
      hzetaSupport hn
  have hmeasure : volume (tsupport zeta) < ⊤ :=
    hzetaSupport.isCompact.measure_lt_top
  have hzetaBounded : BddAbove (Set.range fun xi : ℝ => ‖zeta xi‖) := by
    obtain ⟨C, hC⟩ := hzeta.continuous.bounded_above_of_compact_support hzetaSupport
    refine ⟨C, ?_⟩
    rintro _ ⟨xi, rfl⟩
    exact hC xi
  have hderivCont : Continuous (iteratedDeriv N zeta) :=
    hzeta.continuous_iteratedDeriv N (by simp)
  have hderivSupport : HasCompactSupport (iteratedDeriv N zeta) :=
    aux_hasCompactSupport_iteratedDeriv zeta hzetaSupport N
  have hderivBounded : BddAbove (Set.range fun xi : ℝ => ‖iteratedDeriv N zeta xi‖) := by
    obtain ⟨C, hC⟩ := hderivCont.bounded_above_of_compact_support hderivSupport
    refine ⟨C, ?_⟩
    rintro _ ⟨xi, rfl⟩
    exact hC xi
  let A : ℝ := sSup (Set.range fun xi : ℝ => ‖zeta xi‖)
  let D : ℝ := sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N zeta xi‖)
  let S : ℝ := (2 * Real.pi)⁻¹ ^ N
  let V : ℝ := (volume (tsupport zeta)).toReal
  let M : ℝ := max A (S * D)
  have hApoint (xi : ℝ) : ‖zeta xi‖ ≤ A := by
    exact le_csSup hzetaBounded ⟨xi, rfl⟩
  have hDpoint (xi : ℝ) : ‖iteratedDeriv N zeta xi‖ ≤ D := by
    exact le_csSup hderivBounded ⟨xi, rfl⟩
  have hA : 0 ≤ A := (norm_nonneg (zeta 0)).trans (hApoint 0)
  have hD : 0 ≤ D := (norm_nonneg (iteratedDeriv N zeta 0)).trans (hDpoint 0)
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hV : 0 ≤ V := by
    dsimp [V]
    exact ENNReal.toReal_nonneg
  have hM : 0 ≤ M := hA.trans (le_max_left _ _)
  have hAleM : A ≤ M := le_max_left _ _
  have hSDleM : S * D ≤ M := le_max_right _ _
  have hL1zeta : (∫ xi : ℝ, ‖zeta xi‖) ≤ A * V := by
    exact aux_integralNorm_le_bound_mul_measure_of_support_subset
      (subset_tsupport zeta) hmeasure hApoint
  have hL1deriv : (∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) ≤ D * V := by
    apply aux_integralNorm_le_bound_mul_measure_of_support_subset
      ((subset_tsupport (iteratedDeriv N zeta)).trans
        (aux_tsupport_iteratedDeriv_subset zeta N)) hmeasure
    exact hDpoint
  intro x
  change ‖FourierTransformInv.fourierInv zeta x‖ ≤
    C_smoothDecay2 N * M * V * bracketBump x ^ N
  by_cases hx : x = 0
  · subst x
    have hC : 1 ≤ C_smoothDecay2 N := by
      rw [C_smoothDecay2]
      exact one_le_pow₀ (by norm_num)
    calc
      ‖FourierTransformInv.fourierInv zeta 0‖ ≤ ∫ xi : ℝ, ‖zeta xi‖ :=
        aux_norm_inverseFourier_le_integral_norm zeta 0
      _ ≤ A * V := hL1zeta
      _ ≤ M * V := mul_le_mul_of_nonneg_right hAleM hV
      _ = 1 * (M * V) := by ring
      _ ≤ C_smoothDecay2 N * (M * V) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hM hV)
      _ = C_smoothDecay2 N * M * V * bracketBump 0 ^ N := by
        simp [bracketBump]
        ring
  · have hr : 0 ≤ |x|⁻¹ ^ N := by positivity
    have hdecay' : ‖FourierTransformInv.fourierInv zeta x‖ ≤
        min (∫ xi : ℝ, ‖zeta xi‖)
          (S * |x|⁻¹ ^ N * ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) := by
      refine le_min (aux_norm_inverseFourier_le_integral_norm zeta x) ?_
      simpa only [S] using
        aux_inverseFourier_iteratedDeriv_decay N zeta hzeta hzetaInt x hx
    have hderivTerm :
        S * |x|⁻¹ ^ N * (∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) ≤
          (S * D * |x|⁻¹ ^ N) * V := by
      calc
        S * |x|⁻¹ ^ N * (∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) ≤
            S * |x|⁻¹ ^ N * (D * V) :=
          mul_le_mul_of_nonneg_left hL1deriv (mul_nonneg hS hr)
        _ = (S * D * |x|⁻¹ ^ N) * V := by ring
    have hminL1 :
        min (∫ xi : ℝ, ‖zeta xi‖)
          (S * |x|⁻¹ ^ N * ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) ≤
          V * min A (S * D * |x|⁻¹ ^ N) := by
      calc
        min (∫ xi : ℝ, ‖zeta xi‖)
            (S * |x|⁻¹ ^ N * ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) ≤
            min (A * V) ((S * D * |x|⁻¹ ^ N) * V) :=
          min_le_min hL1zeta hderivTerm
        _ = min A (S * D * |x|⁻¹ ^ N) * V := by
          rw [min_mul_of_nonneg _ _ hV]
        _ = V * min A (S * D * |x|⁻¹ ^ N) := by ring
    have hminM : min A (S * D * |x|⁻¹ ^ N) ≤
        M * min 1 (|x|⁻¹ ^ N) := by
      calc
        min A (S * D * |x|⁻¹ ^ N) ≤ min M (M * |x|⁻¹ ^ N) :=
          min_le_min hAleM (mul_le_mul_of_nonneg_right hSDleM hr)
        _ = M * min 1 (|x|⁻¹ ^ N) := by
          simpa only [mul_one] using (mul_min_of_nonneg 1 (|x|⁻¹ ^ N) hM).symm
    have hbracket : min 1 (|x|⁻¹ ^ N) ≤ C_smoothDecay2 N * bracketBump x ^ N := by
      simpa only [C_smoothDecay2] using min_and_bracket N hN x
    calc
      ‖FourierTransformInv.fourierInv zeta x‖ ≤
          min (∫ xi : ℝ, ‖zeta xi‖)
            (S * |x|⁻¹ ^ N * ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) := hdecay'
      _ ≤ V * min A (S * D * |x|⁻¹ ^ N) := hminL1
      _ ≤ V * (M * min 1 (|x|⁻¹ ^ N)) :=
        mul_le_mul_of_nonneg_left hminM hV
      _ ≤ V * (M * (C_smoothDecay2 N * bracketBump x ^ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbracket hM) hV
      _ = C_smoothDecay2 N * M * V * bracketBump x ^ N := by ring
end Auto
