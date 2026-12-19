-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_low_one_t_ordered_domain
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:44:43.879482+00:00
-- url     : https://prove2.me/submissions/aac126f1-4691-4b24-abf2-60e6bc9971b6

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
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
import Theorems.hex_43.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_reindexed
import Theorems.hex_dc.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_length_drift_38
import Theorems.hex_6f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_complementary_input_sum_gt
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
/-- Every original one-T sharp triple supplies the exact ordered low length domain. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (X : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal X.inputs m)
    (hT : X.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → X.IsDColumn m m)
    (hhead : stationarityTotal X.inputs k < X.pairUnit k k) :
    ∃ (e : Equiv.Perm (Fin 3)) (Y : SharpTriple p), e 2 = k ∧
      (∀ i m, Y.inputs i m = X.inputs (e i) (e m)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e i))) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (e i))) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      Y.IsDColumn 0 0 ∧ Y.IsDColumn 1 1 ∧ Y.IsTColumn 2 2 ∧
      stationarityTotal Y.inputs 2 < Y.pairUnit 2 2 ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ∈ Set.Ioc (0 : ℝ) 1) ∧
      1 < (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) ∧
      (∀ i, (4 / 25 : ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i))) ∧
      (∀ i, (19 / 50 : ℝ) * ((∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) - 1 - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) <
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) := by
  classical
  have hchoose : ∃ e : Equiv.Perm (Fin 3), e 2 = k ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e 1)) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e 0)) := by
    let e0 : Equiv.Perm (Fin 3) := Equiv.swap 2 k
    have he2 : e0 2 = k := by simp only [e0, Equiv.swap_apply_left]
    rcases le_total (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e0 1))) (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (e0 0))) with hh | hh
    · exact ⟨e0, he2, hh⟩
    · refine ⟨(Equiv.swap (0 : Fin 3) 1).trans e0, ?_, ?_⟩
      · have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        simpa only [Equiv.trans_apply, hs2] using he2
      · simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hh
  obtain ⟨e, he2, horder⟩ := hchoose
  obtain ⟨Y, hYi, hYn, hYb, hYp, hYt, hYD, hYT⟩ := X.exists_reindexed e
  have hne (i : Fin 3) (hi : i ≠ 2) : e i ≠ k := by
    intro hh
    exact hi (e.injective (hh.trans he2.symm))
  have hyD (i : Fin 3) (hi : i ≠ 2) : Y.IsDColumn i i :=
    (hYD i i).mpr (hD (e i) (hne i hi))
  have hyT : Y.IsTColumn 2 2 := by
    apply (hYT 2 2).mpr
    simpa only [he2] using hT
  have hyw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by rw [hYt]; exact hw (e m)
  have hyh : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2 := by
    rw [hYt, hYp, he2]
    exact hhead
  have hyl (m : Fin 3) : Y.HasColumnLabel m m := by
    by_cases hm : m = 2
    · subst m
      exact Or.inr hyT
    · exact Or.inl (hyD m hm)
  have hyhAll (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    by_cases hm : m = 2
    · subst m
      exact hyh
    · have hd := (hyD m hm).1
      have htpos := ht.1 m
      linarith only [hd, htpos]
  have hn : ∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ∈ Set.Ioc (0 : ℝ) 1 :=
    fun i => ⟨Y.input_pos i, Y.input_le_one i⟩
  have hsum : 1 < (∑ i : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) := by
    simpa only [Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hyorder : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) := by
    rw [hYn 1, hYn 0]
    exact horder
  refine ⟨e, Y, he2, hYi, hYn, hYb, hyw, hyD 0 (by decide), hyD 1 (by decide), hyT, hyh,
    hyorder, hn, hsum, ?_, ?_⟩
  · exact fun i => Y.low_complementary_input_sum_gt hp hp3 hyw hyl hyhAll i
  · exact fun i => Y.input_length_drift_38 hp (by linarith only [hp3]) i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
