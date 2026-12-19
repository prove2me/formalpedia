-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_oriented
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:28.390609+00:00
-- url     : https://prove2.me/submissions/725aaef3-6865-4b23-a539-d91c4cd3ab1d

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_43.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_Coordinates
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
import Theorems.hex_7b.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_orient
import Theorems.hex_cb.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_orient_add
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
private theorem total_orient (X : Fin 3 → Fin 3 → ℝ)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) :
    stationarityTotal (fun i => orient e sgn (X i)) = orient e sgn (stationarityTotal X) := by
  simp only [stationarityTotal, Fin.sum_univ_three, orient_add]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_orient (X : Fin 3 → Fin 3 → ℝ)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair (fun j => orient e sgn (X j)) i = orient e sgn (stationarityPair X i) := by
  unfold stationarityPair
  rw [total_orient]
  ext m
  simp only [orient, Pi.sub_apply, mul_sub]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Any unit coordinate signs and coordinate permutation preserve actual sharp data. -/
theorem _root_.solution {p : ℝ} (X : SharpTriple p)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (hs : ∀ m, |sgn m| = 1) :
    ∃ Y : SharpTriple p,
      (∀ i, Y.inputs i = orient e sgn (X.inputs i)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i)) ∧
      stationarityTotal Y.inputs = orient e sgn (stationarityTotal X.inputs) := by
  let V : Fin 3 → Fin 3 → ℝ := fun i => orient e sgn (X.inputs i)
  have hi (i : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (V i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i) :=
    lpNorm_orient p e sgn (X.inputs i) hs
  have hb (i : Fin 3) :
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair V i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i) := by
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (fun j => orient e sgn (X.inputs j)) i) = _
    rw [pair_orient]
    exact lpNorm_orient p e sgn (stationarityPair X.inputs i) hs
  have ht : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal V) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X.inputs) := by
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (fun i => orient e sgn (X.inputs i))) = _
    rw [total_orient]
    exact lpNorm_orient p e sgn (stationarityTotal X.inputs) hs
  have hS : inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (V 0) (V 1) (V 2) =
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    unfold inputSizeSum
    rw [hi 0, hi 1, hi 2]
  have hP : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (V 0) (V 1) (V 2) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    dsimp only [V]
    simp only [pairSizeSum, ← orient_add, lpNorm_orient p e sgn _ hs]
  let Y : SharpTriple p := {
    inputs := V
    total_one := ht.trans X.total_one
    input_pos := fun i => by rw [hi i]; exact X.input_pos i
    pair_pos := fun i => by rw [hb i]; exact X.pair_pos i
    input_le_one := fun i => by rw [hi i]; exact X.input_le_one i
    input_sum_gt_one := by rw [hS]; exact X.input_sum_gt_one
    cost_eq := by rw [hP, hS, ht]; exact X.cost_eq }
  exact ⟨Y, (fun _ => rfl), hi, hb, total_orient X.inputs e sgn⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
