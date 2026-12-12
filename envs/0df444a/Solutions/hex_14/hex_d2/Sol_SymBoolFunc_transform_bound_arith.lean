-- Prove2me | solution 1 for SymBoolFunc.transform_bound_arith
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:57.3146+00:00
-- url     : https://prove2.me/submissions/b235be78-87cf-44a7-8fd1-a9f31900802f

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 1.3125 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num [abs_of_pos])
  have h := le_abs_self (Real.exp (1 / 4) - 1 - 1 / 4)
  norm_num at this h ⊢
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem exp_three_quarters_le : Real.exp (3 / 4) ≤ 2.27 := by
  have h := exp_quarter_le
  have e : Real.exp (3 / 4) = Real.exp (1 / 4) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp (1 / 4) ^ 3 ≤ 1.3125 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h 3
    _ ≤ 2.27 := by norm_num

/-- The arithmetic of the local bound: with `ρ = m/(4(V₀ + m + 1))` and `V₀ = 17u/2`. -/
theorem transform_bound_arith__sol {M : ℕ} (hM : 1 ≤ M) {u n g ϱ X : ℝ} (hu : 1 ≤ u) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hϱ : ϱ = M / (4 * (17 / 2 * u + M + 1))) (hX : X ≤ 17 * u)
    (hmn : (M : ℝ) * (n + 1) ≤ 2 * u ^ 2) (hn : 0 ≤ n) :
    (ϱ + g) ^ M * Real.exp ((X / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) / ϱ ^ M ≤
      (24 * (1 + g * (17 / 2 * u) / M)) ^ M := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set m : ℝ := (M : ℝ) with hmdef
  set V := 17 / 2 * u with hV
  have hV0 : 0 < V := by rw [hV]; linarith
  have hden : 0 < 4 * (V + m + 1) := by positivity
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  have hϱV : ϱ * V ≤ m / 4 := by
    rw [hϱ, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]; nlinarith
  have hϱ14 : ϱ ≤ 1 / 4 := by
    rw [hϱ, div_le_div_iff₀ hden (by norm_num)]; nlinarith
  have hϱm : ϱ ≤ m / (4 * V) := by
    rw [hϱ]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hsq : 5 * (n + 1) * ϱ ^ 2 ≤ m / 4 := by
    have h1 : ϱ ^ 2 ≤ (m / (4 * V)) ^ 2 := pow_le_pow_left₀ hϱ0.le hϱm 2
    have h2 : 5 * (n + 1) * (m / (4 * V)) ^ 2 = 5 * m * (m * (n + 1)) / (16 * V ^ 2) := by
      field_simp; ring
    have h3 : 5 * m * (m * (n + 1)) / (16 * V ^ 2) ≤ m / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), hV]
      nlinarith [mul_le_mul_of_nonneg_left hmn (by positivity : (0 : ℝ) ≤ 5 * m)]
    calc 5 * (n + 1) * ϱ ^ 2 ≤ 5 * (n + 1) * (m / (4 * V)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ m / 4 := h2 ▸ h3
  have hE : (X / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2 ≤ 3 / 4 * m := by
    have : X / 2 * ϱ ≤ ϱ * V := by rw [hV]; nlinarith
    nlinarith
  have hexp : Real.exp ((X / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) ≤ Real.exp (3 / 4) ^ M := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by rw [← hmdef]; linarith)
  have hratio : (ϱ + g) / ϱ ≤ 9 * (1 + g * V / m) := by
    rw [div_le_iff₀ hϱ0]
    have e : (ϱ + g) = ϱ * (1 + g / ϱ) := by field_simp
    have hgϱ : g / ϱ = 4 * g * (V + m + 1) / m := by rw [hϱ]; field_simp
    have h1 : 4 * g * (V + m + 1) / m ≤ 8 + 4 * (g * V / m) := by
      rw [div_le_iff₀ (by linarith)]
      have : 4 * (g * V / m) * m = 4 * g * V := by field_simp
      nlinarith
    have : 1 + g / ϱ ≤ 9 * (1 + g * V / m) := by
      rw [hgϱ]; have : 0 ≤ g * V / m := by positivity
      linarith
    rw [e]; nlinarith
  have hbase : (ϱ + g) / ϱ * Real.exp (3 / 4) ≤ 24 * (1 + g * V / m) := by
    have h1 := exp_three_quarters_le
    have h2 : 0 ≤ 1 + g * V / m := by positivity
    calc (ϱ + g) / ϱ * Real.exp (3 / 4) ≤ 9 * (1 + g * V / m) * 2.27 :=
          mul_le_mul hratio h1 (Real.exp_pos _).le (by positivity)
      _ ≤ 24 * (1 + g * V / m) := by nlinarith
  calc (ϱ + g) ^ M * Real.exp ((X / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) / ϱ ^ M
      ≤ (ϱ + g) ^ M * Real.exp (3 / 4) ^ M / ϱ ^ M := by
        gcongr
    _ = ((ϱ + g) / ϱ * Real.exp (3 / 4)) ^ M := by rw [mul_pow, div_pow]; ring
    _ ≤ (24 * (1 + g * V / m)) ^ M :=
        pow_le_pow_left₀ (by positivity) hbase M

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.transform_bound_arith__sol := @SymBoolFunc.transform_bound_arith__sol
