-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_transposition_cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:24.789682+00:00
-- url     : https://prove2.me/submissions/9cc74b15-ebe6-4a68-93d8-da8bfaa31a82

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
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
import Theorems.hex_af.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_column_eq_zero
import Theorems.hex_fd.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_nonneg_of_cost_eq
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem scalarTotal_update (r : Fin 3 → ℝ) (k : Fin 3) :
    scalarTotal (Function.update r k (-scalarTotal r)) = -r k := by
  classical
  fin_cases k <;> simp [scalarTotal, Fin.sum_univ_three, Function.update] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem scalarPair_update (r : Fin 3 → ℝ) (k i : Fin 3) :
    scalarPair (Function.update r k (-scalarTotal r)) i =
      if i = k then scalarPair r k
      else if i = projectionNext k then -scalarPair r (projectionPrev k)
      else -scalarPair r (projectionNext k) := by
  classical
  fin_cases k <;> fin_cases i <;>
    simp [scalarPair, scalarTotal, projectionNext, projectionPrev,
      Fin.sum_univ_three, Function.update] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem rowForm_transposition_difference {n : ℕ} (p ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (k : Fin 3) :
    rowForm p ell X (Function.update r k (-scalarTotal r)) - rowForm p ell X r =
      ((2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) -
        ell / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ (p - 1)) *
          (|scalarTotal r| ^ p - |r k| ^ p) -
      ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ -
        (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹) *
          (|scalarPair r (projectionPrev k)| ^ p - |scalarPair r (projectionNext k)| ^ p) := by
  classical
  simp only [rowForm, scalarTotal_update, scalarPair_update]
  fin_cases k <;>
    simp [Fin.sum_univ_three, projectionNext, projectionPrev, Function.update,
      abs_neg, div_eq_mul_inv] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem scalarTotal_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) :
    scalarTotal (fun i => X i m) = stationarityTotal X m := by
  simp [scalarTotal, stationarityTotal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem scalarPair_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) (i : Fin 3) :
    scalarPair (fun j => X j m) i = stationarityPair X i m := by
  simp [scalarPair, stationarityPair, scalarTotal_column]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem sum_power_eq_norm_power {n : ℕ} {p : ℝ} (hp : 0 < p) (v : Fin n → ℝ) :
    (∑ m, |v m| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
  simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Summed trial-row transposition retains the actual total scale and the original weights. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (k : Fin 3) :
    ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ -
      (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹) *
        (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev k)) ^ p -
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext k)) ^ p) ≤
      ((2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) -
        ell / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ (p - 1)) *
          (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ p - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hh : 0 ≤ ∑ m : Fin n,
      (rowForm p ell X (Function.update (fun i => X i m) k
        (-scalarTotal (fun i => X i m))) - rowForm p ell X (fun i => X i m)) := by
    apply Finset.sum_nonneg
    intro m _
    rw [rowForm_column_eq_zero hp hcost X heq hx hb hw m, sub_zero]
    exact rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw _
  simp only [rowForm_transposition_difference] at hh
  simp only [scalarTotal_column, scalarPair_column,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  rw [sum_power_eq_norm_power hp0 (stationarityTotal X),
    sum_power_eq_norm_power hp0 (X k),
    sum_power_eq_norm_power hp0 (stationarityPair X (projectionPrev k)),
    sum_power_eq_norm_power hp0 (stationarityPair X (projectionNext k))] at hh
  exact sub_nonneg.mp hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
