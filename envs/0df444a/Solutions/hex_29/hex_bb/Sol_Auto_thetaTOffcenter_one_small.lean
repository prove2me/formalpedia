-- Prove2me | solution 1 for Auto.thetaTOffcenter_one_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:49.087169+00:00
-- url     : https://prove2.me/submissions/9a5f5f97-84d3-41ce-9a58-f1466c68afff

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos
public import Theorems.hex_42.hex_db.Thm_Auto_thetaTOffcenter_bracket_sq_le_three_halves
public import Theorems.hex_9a.hex_89.Thm_Auto_thetaTOffcenter_mass
public import Theorems.hex_f1.hex_1e.Thm_Auto_thetaTOffcenter_integrable_shift
public import Theorems.hex_ed.hex_6c.Thm_Auto_thetaTOffcenter_scale
public import Theorems.hex_da.hex_ca.Thm_Auto_thetaTOffcenter_large
public import Theorems.hex_77.hex_83.Thm_Auto_thetaTOffcenter_combine
public import Theorems.hex_2f.hex_de.Thm_Auto_thetaTOffcenter_rpow_seven_halves

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R v w : ℝ) (hR : 0 < R) (hRtwo : 2 ≤ R)
    (hv : ¬ 3 * R ≤ |v|) (hw : 3 * R ≤ |w|) :
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
      126 * (Real.rpow (bracketBump v) (3 / 2 : ℝ) *
        Real.rpow (bracketBump w) (3 / 2 : ℝ)) := by
  have hvsmall : |v| < 3 * R := lt_of_not_ge hv
  have hscale : Real.rpow R (-(3 / 2 : ℝ)) ≤
      Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) *
        Real.rpow (bracketBump v) (3 / 2 : ℝ) := by
    apply thetaTOffcenter_scale R (7 / 2 : ℝ) v hR (by norm_num)
    nlinarith
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
      bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
        (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
          bracketBump (v - t * R) ^ 2 := by
    have hlarge := thetaTOffcenter_large R w t hR hw ht
    have hp : bracketBump (w - t * R) ^ 2 ≤
        9 * Real.rpow (bracketBump w) (3 / 2 : ℝ) := by
      calc
        bracketBump (w - t * R) ^ 2 ≤ (3 * bracketBump w) ^ 2 :=
          pow_le_pow_left₀ (thetaTOffcenter_bracket_pos _).le hlarge 2
        _ = 9 * bracketBump w ^ 2 := by ring
        _ ≤ 9 * Real.rpow (bracketBump w) (3 / 2 : ℝ) := by
          gcongr
          exact thetaTOffcenter_bracket_sq_le_three_halves w
    calc
      bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
          bracketBump (v - t * R) ^ 2 *
            (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) := by
        gcongr
      _ = (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
            bracketBump (v - t * R) ^ 2 := by ring
  have hint : ∫ t : ℝ in Set.Icc 1 2,
      bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
      (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) * (2 * R⁻¹) := by
    calc
      ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
          ∫ t : ℝ in Set.Icc 1 2,
            (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
              bracketBump (v - t * R) ^ 2 := by
        apply MeasureTheory.setIntegral_mono_of_nonneg
        · exact fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · exact fun t ht ↦ hpoint t ht
        · exact (thetaTOffcenter_integrable_shift R v hR).const_mul _ |>.integrableOn
      _ = (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
          ∫ t : ℝ in Set.Icc 1 2, bracketBump (v - t * R) ^ 2 := by
        rw [integral_const_mul]
      _ ≤ (9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) * (2 * R⁻¹) := by
        exact mul_le_mul_of_nonneg_left (thetaTOffcenter_mass R v hR)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (thetaTOffcenter_bracket_pos w).le _))
  calc
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v - t * R) ^ 2 * bracketBump (w - t * R) ^ 2 ≤
        Real.rpow R (-(1 / 2 : ℝ)) *
          ((9 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) * (2 * R⁻¹)) := by
      exact mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hR.le _)
    _ = (18 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
        (Real.rpow R (-(1 / 2 : ℝ)) * R⁻¹) := by ring
    _ = (18 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
        Real.rpow R (-(3 / 2 : ℝ)) := by rw [thetaTOffcenter_combine R hR]
    _ ≤ (18 * Real.rpow (bracketBump w) (3 / 2 : ℝ)) *
        (Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ) *
          Real.rpow (bracketBump v) (3 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (thetaTOffcenter_bracket_pos w).le _))
    _ = (18 * Real.rpow (7 / 2 : ℝ) (3 / 2 : ℝ)) *
        (Real.rpow (bracketBump v) (3 / 2 : ℝ) *
          Real.rpow (bracketBump w) (3 / 2 : ℝ)) := by ring
    _ ≤ 126 * (Real.rpow (bracketBump v) (3 / 2 : ℝ) *
          Real.rpow (bracketBump w) (3 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · nlinarith [thetaTOffcenter_rpow_seven_halves]
      · exact mul_nonneg (Real.rpow_nonneg (thetaTOffcenter_bracket_pos v).le _)
          (Real.rpow_nonneg (thetaTOffcenter_bracket_pos w).le _)
end Auto
