-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.stationarity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:06.254484+00:00
-- url     : https://prove2.me/submissions/3215d312-fa87-41f0-b449-f8e95638f019

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_ae.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_cost_fin_three
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem stationarityPair_zero (X : Fin 3 → ι → ℝ) :
    stationarityPair X 0 = X 1 + X 2 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem stationarityPair_one (X : Fin 3 → ι → ℝ) :
    stationarityPair X 1 = X 0 + X 2 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem stationarityPair_two (X : Fin 3 → ι → ℝ) :
    stationarityPair X 2 = X 0 + X 1 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem stationarityTotal_line (X H : Fin 3 → ι → ℝ) (t : ℝ) :
    stationarityTotal (X + t • H) = stationarityTotal X + t • stationarityTotal H := by
  simp [stationarityTotal, Finset.sum_add_distrib, Finset.smul_sum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem stationarityPair_line (X H : Fin 3 → ι → ℝ) (t : ℝ) (j : Fin 3) :
    stationarityPair (X + t • H) j = stationarityPair X j + t • stationarityPair H j := by
  rw [stationarityPair, stationarityTotal_line]
  change stationarityTotal X + t • stationarityTotal H - (X j + t • H j) = _
  unfold stationarityPair
  module
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private noncomputable def stationarityCost (p ell : ℝ) (X : Fin 3 → ι → ℝ) : ℝ :=
  (2 - ell) * (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j)) + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) -
    ∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private noncomputable def stationaritySlope (p ell : ℝ) (X H : Fin 3 → ι → ℝ) : ℝ :=
  (2 - ell) * (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (X j) (H j)) +
    ell * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityTotal X) (stationarityTotal H) -
      ∑ j, _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityPair X j) (stationarityPair H j)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem stationarityCost_eq (p ell : ℝ) (X : Fin 3 → ι → ℝ) :
    stationarityCost p ell X =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) - pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) := by
  simp only [stationarityCost, Fin.sum_univ_three, stationarityPair_zero,
    stationarityPair_one, stationarityPair_two, inputSizeSum, pairSizeSum]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem vector_ne_zero_of_norm_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ}
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : v ≠ 0 := by
  intro he
  have hz : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v = 0 := by rw [he, lpNorm_zero hp]
  exact hv.ne' hz
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem hasDerivAt_stationarityCost {p : ℝ} (hp : 2 < p) (ell : ℝ)
    (X H : Fin 3 → ι → ℝ) (hx : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j))
    (hb : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) :
    HasDerivAt (fun t : ℝ => stationarityCost p ell (X + t • H))
      (stationaritySlope p ell X H) 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hi (j : Fin 3) : HasDerivAt (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j + t • H j))
      (_root_.HlawkaSchatten.DiagonalConstruction.normSlope p (X j) (H j)) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_lpNorm_line hp1 (X j) (H j) 0
      (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 (hx j))
  have ht : HasDerivAt
      (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X + t • stationarityTotal H))
      (_root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityTotal X) (stationarityTotal H)) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_lpNorm_line hp1 (stationarityTotal X) (stationarityTotal H) 0
        (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 hw)
  have hj (j : Fin 3) : HasDerivAt
      (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j + t • stationarityPair H j))
      (_root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityPair X j) (stationarityPair H j)) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_lpNorm_line hp1 (stationarityPair X j) (stationarityPair H j) 0
        (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 (hb j))
  have hh := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hi j)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j))
  convert! hh using 1
  funext t
  simp only [stationarityCost, stationarityTotal_line, stationarityPair_line,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem stationaritySlope_eq_zero {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X H : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j)) (hb : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) : stationaritySlope p ell X H = 0 := by
  let F := fun t : ℝ => stationarityCost p ell (X + t • H)
  have hzero : F 0 = 0 := by
    simp only [F, zero_smul, add_zero, stationarityCost_eq]
    linarith [heq]
  have hnonneg (t : ℝ) : 0 ≤ F t := by
    have hh := hcost ((X + t • H) 0) ((X + t • H) 1) ((X + t • H) 2)
    have he : stationarityTotal (X + t • H) =
        (X + t • H) 0 + (X + t • H) 1 + (X + t • H) 2 := by
      exact Fin.sum_univ_three _
    rw [← he] at hh
    change 0 ≤ stationarityCost p ell (X + t • H)
    rw [stationarityCost_eq]
    linarith [hh]
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall fun t => by
    rw [hzero]
    exact hnonneg t
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_stationarityCost hp ell X H hx hb hw)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem normSlope_zero (p : ℝ) (v : ι → ℝ) : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v 0 = 0 := by
  simp [_root_.HlawkaSchatten.DiagonalConstruction.normSlope, _root_.HlawkaSchatten.DiagonalConstruction.powerPair]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- Equality in the all-triples cost gives the actual directional stationarity equation. -/
private theorem cost_stationarity_directional {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j)) (hb : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (i : Fin 3) (h : ι → ℝ) :
    (2 - ell) * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (X i) h + ell * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityTotal X) h =
      _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityPair X (projectionNext i)) h +
        _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (stationarityPair X (projectionPrev i)) h := by
  fin_cases i
  · have hh := stationaritySlope_eq_zero hp hcost X ![h, 0, 0] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith
  · have hh := stationaritySlope_eq_zero hp hcost X ![0, h, 0] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith
  · have hh := stationaritySlope_eq_zero hp hcost X ![0, 0, h] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The coordinate equation uses the normalized total, with no extra factor of the exponent. -/
private theorem cost_stationarity_coordinates {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X j)) (hb : ∀ j, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X j))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (i : Fin 3) (m : ι) :
    (2 - ell) * _root_.HlawkaSchatten.powerGradient p (X i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev i))) -
      ell * _root_.HlawkaSchatten.powerGradient p (stationarityTotal X m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) := by
  classical
  have hh := cost_stationarity_directional hp hcost X heq hx hb hw i (Pi.single m 1)
  rw [normSlope_eq_unitGradient hp _ _ (hx i), normSlope_eq_unitGradient hp _ _ hw,
    normSlope_eq_unitGradient hp _ _ (hb (projectionNext i)),
    normSlope_eq_unitGradient hp _ _ (hb (projectionPrev i))] at hh
  simp [Pi.single_apply] at hh
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- All premises of normalized coordinate stationarity are discharged by actual sharp data. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (X.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionPrev i))) -
      sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal X.inputs m) := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one]; norm_num
  have h := cost_stationarity_coordinates hp2 (sharpReciprocal_cost_fin_three hp1)
    X.inputs X.cost_eq X.input_pos X.pair_pos hw i m
  simpa only [X.total_one, div_one] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
