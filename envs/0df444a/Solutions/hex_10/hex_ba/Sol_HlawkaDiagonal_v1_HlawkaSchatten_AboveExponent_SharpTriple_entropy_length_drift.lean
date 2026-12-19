-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.entropy_length_drift
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:30:36.881469+00:00
-- url     : https://prove2.me/submissions/e252fa6e-718e-4f26-9bc6-64a7b8b4bcba

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_6a.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyDriftFoundations
import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_bb.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_classicalPowerDefect_eq
import Theorems.hex_3c.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_matched_defect
import Theorems.hex_08.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_classicalPowerDefect_at_critical
import Theorems.hex_0e.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_classicalPowerDefect_hasDerivAt_exponent
import Theorems.hex_a8.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_criticalExponent_mem_drift_interval
import Theorems.hex_8e.hex_2c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_exp_le_geometric
import Theorems.hex_ff.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_compare_three
import Theorems.hex_f6.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_integratingFactor_quadratic_bound
import Theorems.hex_ae.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_hasDerivAt
import Theorems.hex_f7.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_le_chord
import Theorems.hex_2a.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reciprocalExponent_mem
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual defect is controlled by each selected fixed input, without sharp-data assumptions. -/
private theorem classicalPowerDefect_drift {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (x : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    -classicalPowerDefect p x ≤
      (1 / criticalExponent - 1 / p) *
        ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x i) /
        (1 - (11 / 20) * (1 / criticalExponent - 1 / p)) := by
  let a := criticalExponent
  let h := 1 / a - 1 / p
  let u : ℝ → ℝ := fun z => 1 / (1 / a - z)
  let G : ℝ → ℝ := fun z => classicalPowerDefect (u z) x
  let F : ℝ → ℝ := fun z =>
    (∑ j, centeredEntropyNorm (u z) (x j)) + centeredEntropyNorm (u z) (stationarityTotal x) -
      ∑ j, centeredEntropyNorm (u z) (stationarityPair x j)
  let N := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x i)
  let B := (107 / 50 : ℝ) + 39 * a / 20
  let D := 39 * a * p / 20
  have ha : 0 < a := by dsimp only [a]; linarith only [two_lt_criticalExponent]
  have hap : a < p := hp
  have hp0 : 0 < p := ha.trans hap
  have hh : 0 ≤ h := sub_nonneg.mpr ((one_div_le_one_div hp0 ha).mpr hap.le)
  have ha27 : (27 / 10 : ℝ) < a := by
    have := criticalExponent_mem_drift_interval.1
    dsimp only [a]
    linarith only [this]
  have ha271 : a ≤ (271 / 100 : ℝ) := criticalExponent_mem_drift_interval.2.le
  have hN : 0 ≤ N := lpNorm_nonneg p (x i)
  have hpath (z : ℝ) (hz : z ∈ Set.Icc 0 h) :
      0 < 1 / a - z ∧ u z ∈ Set.Icc a p := reciprocalExponent_mem ha hap.le hz
  have hgz (z : ℝ) (hz : z ∈ Set.Icc 0 h) :
      HasDerivAt G (-(F z + (11 / 20 : ℝ) * G z)) z := by
    have hu0 : 0 < u z := ha.trans_le (hpath z hz).2.1
    have hg := classicalPowerDefect_hasDerivAt_exponent hu0 x
    have hu := reciprocalExponent_hasDerivAt (hpath z hz).1
    have hd := hg.comp z hu
    convert! hd using 1
    change -(F z + (11 / 20 : ℝ) * G z) =
      -(F z + (11 / 20 : ℝ) * G z) / (u z) ^ 2 * (1 / (1 / a - z) ^ 2)
    have he : 1 / (1 / a - z) ^ 2 = (u z) ^ 2 := by simp only [u, one_div, inv_pow]
    rw [he]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hu0.ne')).symm
  have hu0 : u 0 = a := by dsimp only [u]; simp only [sub_zero, one_div_one_div]
  have huh : u h = p := by
    dsimp only [u, h]
    have he : 1 / a - (1 / a - 1 / p) = 1 / p := by ring
    rw [he, one_div_one_div]
  have hzero : 0 ≤ G 0 := by
    dsimp only [G]
    rw [hu0]
    exact classicalPowerDefect_at_critical x
  have hlower (z : ℝ) (hz : z ∈ Set.Icc 0 h) :
      -(Real.exp ((11 / 20 : ℝ) * h) * N * (B + D * z)) ≤
        Real.exp ((11 / 20 : ℝ) * (z - h)) *
          (-(F z + (11 / 20 : ℝ) * G z) + (11 / 20 : ℝ) * G z) := by
    have hu0' : 0 < u z := ha.trans_le (hpath z hz).2.1
    have hup : u z ≤ p := (hpath z hz).2.2
    have hu27 : (27 / 10 : ℝ) ≤ u z := ha27.le.trans (hpath z hz).2.1
    have hu4 : u z ≤ (17 / 4 : ℝ) := hup.trans hp4
    have hm := centeredEntropyNorm_matched_defect ⟨hu27, hu4⟩ x i
    change |F z| ≤ ((107 / 50 : ℝ) + 39 * u z / 20) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (u z) (x i) at hm
    have hn := finitePowerNorm_compare_three hu0' hup (x i)
    have he : 1 / u z - 1 / p = h - z := by
      dsimp only [u, h]
      rw [one_div_one_div]
      ring
    rw [he] at hn
    have hch := reciprocalExponent_le_chord ha hap.le hz
    have hcoef : (107 / 50 : ℝ) + 39 * u z / 20 ≤ B + D * z := by
      dsimp only [B, D]
      change 1 / (1 / a - z) ≤ a + a * p * z at hch
      dsimp only [u]
      linarith only [hch]
    have hc0 : 0 ≤ (107 / 50 : ℝ) + 39 * u z / 20 := by linarith only [hu0']
    have hI0 : 0 ≤ B + D * z := hc0.trans hcoef
    have hF : F z ≤ (B + D * z) * (Real.exp (Real.log 3 * (h - z)) * N) := by
      calc
        F z ≤ |F z| := le_abs_self _
        _ ≤ _ := hm
        _ ≤ ((107 / 50 : ℝ) + 39 * u z / 20) *
            (Real.exp (Real.log 3 * (h - z)) * N) := mul_le_mul_of_nonneg_left hn hc0
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg (Real.exp_pos _).le hN)
    have hexp : Real.exp ((11 / 20 : ℝ) * (z - h)) *
        Real.exp (Real.log 3 * (h - z)) ≤ Real.exp ((11 / 20 : ℝ) * h) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl : Real.log 3 ≤ (11 / 10 : ℝ) := by linarith only [Real.log_three_lt_d9]
      have hlm := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz.2)
      nlinarith only [hlm, hz.1]
    have hscaled : Real.exp ((11 / 20 : ℝ) * (z - h)) * F z ≤
        Real.exp ((11 / 20 : ℝ) * h) * N * (B + D * z) := by
      calc
        _ ≤ Real.exp ((11 / 20 : ℝ) * (z - h)) *
            ((B + D * z) * (Real.exp (Real.log 3 * (h - z)) * N)) :=
          mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
        _ = (Real.exp ((11 / 20 : ℝ) * (z - h)) * Real.exp (Real.log 3 * (h - z))) *
            ((B + D * z) * N) := by ring
        _ ≤ Real.exp ((11 / 20 : ℝ) * h) * ((B + D * z) * N) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg hI0 hN)
        _ = _ := by ring
    nlinarith only [hscaled]
  have hraw := integratingFactor_quadratic_bound hh hgz hzero hlower
  have hrel : a * p * h = p - a := by
    dsimp only [h]
    field_simp [ha.ne', hp0.ne']
    <;> ring
  have harea : B * h + D / 2 * h ^ 2 =
      h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) := by
    calc
      _ = h * ((107 / 50 : ℝ) + 39 * a / 20 + (39 / 40) * (a * p * h)) := by
        dsimp only [B, D]
        ring
      _ = _ := by rw [hrel]; ring
  have hh1 : h < 1 := by
    have hi : 1 / a < 1 := (div_lt_one ha).mpr (by linarith only [ha27])
    have hpInv := one_div_pos.mpr hp0
    dsimp only [h]
    linarith only [hi, hpInv]
  have hch : (11 / 20 : ℝ) * h < 1 := by nlinarith only [hh, hh1]
  have hden : 0 < 1 - (11 / 20 : ℝ) * h := sub_pos.mpr hch
  have hK : 0 ≤ h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) * N := by
    apply mul_nonneg _ hN
    apply mul_nonneg hh
    linarith only [ha, hp0]
  have hout : -classicalPowerDefect p x ≤
      h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) * N / (1 - (11 / 20 : ℝ) * h) := by
    calc
      _ = -G h := by dsimp only [G]; rw [huh]
      _ ≤ Real.exp ((11 / 20 : ℝ) * h) * N * (B * h + D / 2 * h ^ 2) := hraw
      _ = Real.exp ((11 / 20 : ℝ) * h) *
          (h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) * N) := by rw [harea]; ring
      _ ≤ (1 / (1 - (11 / 20 : ℝ) * h)) *
          (h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) * N) :=
        mul_le_mul_of_nonneg_right (exp_le_geometric hch) hK
      _ = _ := by ring
  have hcoef : h * ((107 / 50 : ℝ) + (39 / 40) * (a + p)) * N ≤
      h * ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    apply mul_le_mul_of_nonneg_left _ hh
    linarith only [ha271]
  exact hout.trans (div_le_div_of_nonneg_right hcoef hden.le)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual sharp equality converts the fixed-input estimate to the original length drift. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (x : SharpTriple p) (i : Fin 3) :
    (1 - sharpReciprocal p) *
      (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1) ≤
      (1 / criticalExponent - 1 / p) *
        ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x.inputs i) /
        (1 - (11 / 20) * (1 / criticalExponent - 1 / p)) := by
  have h := classicalPowerDefect_drift hp hp4 x.inputs i
  rw [x.classicalPowerDefect_eq] at h
  simpa only [neg_mul, neg_neg] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
