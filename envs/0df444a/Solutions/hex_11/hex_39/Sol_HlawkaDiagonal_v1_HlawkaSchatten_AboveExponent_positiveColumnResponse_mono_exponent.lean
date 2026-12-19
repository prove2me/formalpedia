-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.positiveColumnResponse_mono_exponent
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:45.869498+00:00
-- url     : https://prove2.me/submissions/1a0087fd-d08f-4c93-bd81-81ee22828c35

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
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
import Theorems.hex_89.hex_4e.Thm_HlawkaSchatten_convexOn_abs_rpow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem pair_power_spread {q a b u v : ℝ} (hq : 1 ≤ q)
    (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    |a| ^ q + |b| ^ q ≤ |u| ^ q + |v| ^ q := by
  have hva : v ≤ a := by linarith only [hsum, hb]
  have hvu : v ≤ u := hva.trans ha
  rcases eq_or_lt_of_le hvu with he | he
  · subst v
    have hea : a = u := by linarith only [hsum, ha, hb]
    have heb : b = u := by linarith only [hsum, ha, hb]
    rw [hea, heb]
  · have hd : 0 < u - v := sub_pos.mpr he
    let theta := (a - v) / (u - v)
    let eta := (u - a) / (u - v)
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hva) hd.le
    have he' : 0 ≤ eta := div_nonneg (sub_nonneg.mpr ha) hd.le
    have hsumt : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqA : eta * v + theta * u = a := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqB : theta * v + eta * u = b := by
      have hb' : b = u + v - a := by linarith only [hsum]
      rw [hb']
      dsimp only [theta, eta]
      field_simp [hd.ne']
      ring
    have hca := (_root_.HlawkaSchatten.convexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (_root_.HlawkaSchatten.convexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have heq : eta * |v| ^ q + theta * |u| ^ q +
        (theta * |v| ^ q + eta * |u| ^ q) = |u| ^ q + |v| ^ q := by
      calc
        _ = (theta + eta) * (|u| ^ q + |v| ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact heq ▸ add_le_add hca hcb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The entire genuine scalar response is monotone in the positive exponent. -/
theorem _root_.solution {s u x t : ℝ} (hs : 1 < s) (hsu : s ≤ u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse s x t ≤ positiveColumnResponse u x t := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hu : 0 < u := hs0.trans_le hsu
  have ht0 : 0 ≤ t := hx.1.trans hxt
  let B := 1 + t ^ s - x ^ s
  let C := 1 + t ^ u - x ^ u
  have hxp : x ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hs0.le
  have hxtp := Real.rpow_le_rpow hx.1 hxt hs0.le
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hxtp]
  have hBt : t ^ s ≤ B := by dsimp only [B]; linarith only [hxp]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hC : 0 < C := by
    have hp := Real.rpow_le_rpow hx.1 hxt hu.le
    dsimp only [C]
    linarith only [hp]
  have hsum : (1 : ℝ) + t ^ s = B + x ^ s := by dsimp only [B]; ring
  have hpower := pair_power_spread ((one_le_div hs0).mpr hsu) hsum hB1 hBt
  rw [abs_one, Real.one_rpow, abs_of_nonneg (Real.rpow_nonneg ht0 s), abs_of_pos hB,
    abs_of_nonneg (Real.rpow_nonneg hx.1 s), ← Real.rpow_mul ht0,
    ← Real.rpow_mul hx.1] at hpower
  have he : s * (u / s) = u := by field_simp [hs0.ne']
  simp only [he] at hpower
  have hmain : C ≤ B ^ (u / s) := by dsimp only [C]; linarith only [hpower]
  have hroot := Real.rpow_le_rpow hC.le hmain (one_div_pos.mpr hu).le
  rw [← Real.rpow_mul hB.le] at hroot
  have heroot : (u / s) * (1 / u) = 1 / s := by field_simp [hs0.ne', hu.ne']
  rw [heroot] at hroot
  unfold positiveColumnResponse
  exact div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos hC (1 / u)) hroot
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
