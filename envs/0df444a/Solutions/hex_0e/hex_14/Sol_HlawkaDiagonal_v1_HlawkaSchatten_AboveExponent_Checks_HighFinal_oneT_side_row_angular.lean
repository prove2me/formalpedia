-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.oneT_side_row_angular
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:30:49.491492+00:00
-- url     : https://prove2.me/submissions/5ee7d2a9-1429-4569-8ed9-8fe28d6e41cd

import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_96.hex_27.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherSideData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_5e.hex_60.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_side_family_actual
import Theorems.hex_4e.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_side_family_domain
import Theorems.hex_d7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_side_row_real_guards
import Theorems.hex_97.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_rational_weight_constant
import Theorems.hex_35.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_rational_weight_lower
import Theorems.hex_cb.hex_48.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_side_weight_z_change
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- The original clipped affine expression is paid throughout the entire closed(d,t) square. -/
private theorem oneT_side_row_family (row : Fin 6) {d t : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let P := parameterAt row
    let N : ℝ := sideNAt row
    let w := min ((P.v : ℝ) / 2) ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2))
    2 * d ^ 2 * ((P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)) * (1 - t ^ 2) <
      (P.D : ℝ) * (1 + d) ^ 2 := by
  let P := parameterAt row
  let N : ℝ := sideNAt row
  let c := (P.v : ℝ) / 2
  let w := min c ((3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2))
  let C := (P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)
  let E1 := (P.k : ℝ) - c - (P.L : ℝ) / 2 - ((P.L : ℝ) / 2 - c * t) * d
  let E2 := (P.k : ℝ) - 3 * N / 10 - (P.L : ℝ) / 2 - ((P.L : ℝ) / 2 + 2 * N / 5 - c * t) * d
  change 2 * d ^ 2 * C * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2
  have hguards := side_row_real_guards row
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact_mod_cast hguards.1.le
  have hvN : (P.v : ℝ) ≤ 4 * N / 5 := by
    dsimp only [P, N]
    exact_mod_cast hguards.2.1
  have hupper : w ≤ c := min_le_left _ _
  have hfac : 0 ≤ 1 - t ^ 2 := by
    have hh := (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
    nlinarith only [hh]
  have hfirst : 2 * d ^ 2 * E1 * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
    have hh := side_family_actual row false (by intro h; cases h) hd.1 ht
    simp only [sideCoefficientsAt, Bool.false_eq_true, ↓reduceIte] at hh
    convert! hh using 1 <;> dsimp only [E1, c, P, sideCoefficientsAt] <;> push_cast <;> ring
  by_cases hrow : row.val < 4
  · have hsecond : 2 * d ^ 2 * E2 * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
      have hh := side_family_actual row true (by intro _; exact hrow) hd.1 ht
      simp only [sideCoefficientsAt, ↓reduceIte] at hh
      convert! hh using 1 <;> dsimp only [E2, c, N, P, sideCoefficientsAt] <;> push_cast <;> ring
    have hlower := oneT_side_rational_weight_lower hN hvN hd
    change min c (3 * N / 10 + 2 * N * d / 5) ≤ w at hlower
    have hwt := mul_le_mul_of_nonneg_right hupper (mul_nonneg hd.1 ht.1)
    have hchoice : C ≤ E1 ∨ C ≤ E2 := by
      rcases le_total c (3 * N / 10 + 2 * N * d / 5) with hc | hc
      · have hw : c ≤ w := by simpa only [min_eq_left hc] using hlower
        left
        dsimp only [C, E1]
        nlinarith only [hw, hwt]
      · have hw : 3 * N / 10 + 2 * N * d / 5 ≤ w := by
          simpa only [min_eq_right hc] using hlower
        right
        dsimp only [C, E2]
        nlinarith only [hw, hwt]
    rcases hchoice with hc | hc
    · have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * d ^ 2)) hfac
      exact hh.trans_lt hfirst
    · have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * d ^ 2)) hfac
      exact hh.trans_lt hsecond
  · have hvN' : (P.v : ℝ) ≤ 3 * N / 5 := by
      dsimp only [P, N]
      exact_mod_cast hguards.2.2.1 (Nat.le_of_not_gt hrow)
    have hw : w = c := oneT_side_rational_weight_constant hN hd.1 hvN'
    have hC : C = E1 := by dsimp only [C, E1]; rw [hw]; ring
    rw [hC]
    exact hfirst
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- Original strict side estimate(9), valid for every physical angle on every original row. -/
theorem _root_.solution (row : Fin 6) {z f : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hf : f ∈ Set.Icc (0 : ℝ) (1 - z)) :
    let P := parameterAt row
    let N : ℝ := sideNAt row
    let w := min ((P.v : ℝ) / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
    let B := ((P.k : ℝ) - w) * (1 + z) - (P.L : ℝ) + w * f
    B * ((1 - z) ^ 2 - f ^ 2) < 2 * (1 + z) * (P.D : ℝ) := by
  let P := parameterAt row
  let N : ℝ := sideNAt row
  let w := min ((P.v : ℝ) / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
  let B := ((P.k : ℝ) - w) * (1 + z) - (P.L : ℝ) + w * f
  change B * ((1 - z) ^ 2 - f ^ 2) < 2 * (1 + z) * (P.D : ℝ)
  have hDq := (side_family_domain row false (by intro h; cases h)).2.2.2.1
  change 0 < P.D at hDq
  have hD : (0 : ℝ) < P.D := by exact_mod_cast hDq
  rcases eq_or_lt_of_le hz.2 with he | he
  · subst z
    have hf0 : f = 0 := by linarith only [hf.1, hf.2]
    subst f
    nlinarith only [hD]
  · let d := (1 - z) / (1 + z)
    let t := f / (1 - z)
    let C := (P.k : ℝ) - (P.L : ℝ) * (1 + d) / 2 - w * (1 - d * t)
    have hden : 0 < 1 + z := by linarith only [hz.1]
    have hzn : 0 < 1 - z := sub_pos.mpr he
    have hchange := oneT_side_weight_z_change (N := N) hz
    have hd : d ∈ Set.Icc (0 : ℝ) 1 := hchange.1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hf.1 hzn.le, (div_le_one hzn).mpr hf.2⟩
    have hfamily : 2 * d ^ 2 * C * (1 - t ^ 2) < (P.D : ℝ) * (1 + d) ^ 2 := by
      have hh := oneT_side_row_family row hd ht
      have hw := hchange.2
      change (N / 2) / (1 + 2 * z ^ 2 / 3) =
        (3 * N / 2) * (1 + d) ^ 2 / (5 + 2 * d + 5 * d ^ 2) at hw
      dsimp only [C, w]
      rw [hw]
      convert! hh using 1 <;> dsimp only [P, N] <;> ring
    have hid : (2 * (1 + z) * (P.D : ℝ) - B * ((1 - z) ^ 2 - f ^ 2)) * (1 + d) ^ 2 =
        2 * (1 + z) * ((P.D : ℝ) * (1 + d) ^ 2 - 2 * d ^ 2 * C * (1 - t ^ 2)) := by
      dsimp only [B, C, d, t]
      field_simp [hden.ne', hzn.ne']
      <;> ring
    have hpos : 0 < (2 * (1 + z) * (P.D : ℝ) - B * ((1 - z) ^ 2 - f ^ 2)) * (1 + d) ^ 2 := by
      rw [hid]
      exact mul_pos (by linarith only [hden]) (sub_pos.mpr hfamily)
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) (sq_nonneg (1 + d))
    exact (not_lt_of_ge hh) hpos
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
