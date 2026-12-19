-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:26:08.413193+00:00
-- url     : https://prove2.me/submissions/27a1b41c-5298-4590-b2b2-614e0aadefa0

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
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
import Theorems.hex_60.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_comp_equiv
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
private theorem pair_vectors (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair X i = X (projectionNext i) + X (projectionPrev i) := by
  ext m
  change stationarityTotal X m - X i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_sum (p : ℝ) (X : Fin 3 → Fin 3 → ℝ) :
    (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i)) = pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) := by
  simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
    add_comm, add_left_comm, add_assoc]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Any simultaneous permutation gives actual sharp data with the exact original labels and own norms. -/
theorem _root_.solution {p : ℝ} (X : SharpTriple p) (e : Equiv.Perm (Fin 3)) :
    ∃ Y : SharpTriple p,
      (∀ i m, Y.inputs i m = X.inputs (e i) (e m)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e i))) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (e i))) ∧
      (∀ i m, Y.pairUnit i m = X.pairUnit (e i) (e m)) ∧
      (∀ m, stationarityTotal Y.inputs m = stationarityTotal X.inputs (e m)) ∧
      (∀ i m, Y.IsDColumn i m ↔ X.IsDColumn (e i) (e m)) ∧
      (∀ i m, Y.IsTColumn i m ↔ X.IsTColumn (e i) (e m)) := by
  let V : Fin 3 → Fin 3 → ℝ := fun i m => X.inputs (e i) (e m)
  have htotal : stationarityTotal V = stationarityTotal X.inputs ∘ e := by
    ext m
    simp only [stationarityTotal, Finset.sum_apply, Function.comp_apply, V]
    exact Equiv.sum_comp e (fun i => X.inputs i (e m))
  have hpair (i : Fin 3) : stationarityPair V i = stationarityPair X.inputs (e i) ∘ e := by
    ext m
    change stationarityTotal V m - V i m = stationarityTotal X.inputs (e m) - X.inputs (e i) (e m)
    rw [htotal]
    rfl
  have hi (i : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (V i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e i)) := by
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e i) ∘ e) = _
    exact lpNorm_comp_equiv p _ e
  have hb (i : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair V i) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (e i)) := by
    rw [hpair]
    exact lpNorm_comp_equiv p _ e
  have ht : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal V) = 1 := by
    rw [htotal, lpNorm_comp_equiv]
    exact X.total_one
  have hS : inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (V 0) (V 1) (V 2) =
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    have hh : (∑ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (V i)) = ∑ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i) := by
      simp_rw [hi]
      exact Equiv.sum_comp e (fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    simpa only [Fin.sum_univ_three, inputSizeSum] using hh
  have hP : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (V 0) (V 1) (V 2) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    rw [← pair_sum p V, ← pair_sum p X.inputs]
    simp_rw [hb]
    exact Equiv.sum_comp e (fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))
  let Y : SharpTriple p := {
    inputs := V
    total_one := ht
    input_pos := fun i => by rw [hi]; exact X.input_pos _
    pair_pos := fun i => by rw [hb]; exact X.pair_pos _
    input_le_one := fun i => by rw [hi]; exact X.input_le_one _
    input_sum_gt_one := by rw [hS]; exact X.input_sum_gt_one
    cost_eq := by
      rw [hP, hS, ht]
      simpa only [X.total_one] using X.cost_eq }
  have hYi (i m : Fin 3) : Y.inputs i m = X.inputs (e i) (e m) := rfl
  have hYp (i m : Fin 3) : Y.pairUnit i m = X.pairUnit (e i) (e m) := by
    unfold SharpTriple.pairUnit
    rw [hb]
    change stationarityPair V i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (e i)) = _
    rw [hpair]
    rfl
  have hYt (m : Fin 3) : stationarityTotal Y.inputs m = stationarityTotal X.inputs (e m) := by
    change stationarityTotal V m = _
    rw [htotal]
    rfl
  refine ⟨Y, hYi, hi, hb, hYp, hYt, ?_, ?_⟩
  · intro i m
    constructor
    · intro hd
      refine ⟨by simpa only [hYi] using hd.1, ?_⟩
      intro j hji
      have hj : e.symm j ≠ i := by intro hh; exact hji (by rw [← e.apply_symm_apply j, hh])
      simpa only [hYi, e.apply_symm_apply] using hd.2 (e.symm j) hj
    · intro hd
      refine ⟨by simpa only [hYi] using hd.1, ?_⟩
      intro j hji
      have hj : e j ≠ e i := fun hh => hji (e.injective hh)
      simpa only [hYi] using hd.2 (e j) hj
  · intro i m
    constructor
    · intro ht
      constructor
      · intro j
        simpa only [hYi, e.apply_symm_apply] using ht.1 (e.symm j)
      · intro j
        simpa only [hYp, e.apply_symm_apply] using ht.2 (e.symm j)
    · intro ht
      constructor
      · intro j
        simpa only [hYi] using ht.1 (e j)
      · intro j
        simpa only [hYp] using ht.2 (e j)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
