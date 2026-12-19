-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.not_low_cell_payload
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:28:03.269774+00:00
-- url     : https://prove2.me/submissions/a1257f49-ad7c-4eb3-8850-25b33f4aa336

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_8d.hex_f7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_f3.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualFeatures
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
import Definitions.hex_73.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowVertexPrimal
import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
import Definitions.hex_78.hex_e3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportCoefficients
import Definitions.hex_29.hex_aa.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportLower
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
import Theorems.hex_f8.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_bonus_real_nonneg
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_ac.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_coefficient_cast
import Theorems.hex_de.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_vertex_primal_strict
import Theorems.hex_75.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_actual_vertex_identity
import Theorems.hex_c3.hex_cf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_t_support_ge_actual_target
import Theorems.hex_ba.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_original_vertex_size_identity
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_44.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_vertex_target_mix
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- Each literal vertex uses the SAME common theta when interpreted as a real primal score. -/
private theorem Checks.MainLow.LowCellPayload.vertex_coefficient_identity
    (cell : LowCellPayload) {p : ℝ} (Y : SharpTriple p) (v : Fin cell.vertexCount) :
    Y.lowVertexPrimal (cell.parameters v) =
      mainFeatureValue
        (mainSupportCoefficient (fun j => ((cell.parameters v).point j : ℝ))
          (fun j => (cell.theta j : ℝ)) ((cell.parameters v).u : ℝ))
        Y.mainFeatures (fun j => ((cell.parameters v).e j : ℝ)) Y.mainBonusFeatures := by
  simp only [SharpTriple.lowVertexPrimal, LowParameters.coefficient_cast, cell.sameTheta v]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- A complete original payload excludes the actual D/D/T triple on its exact guarded vertex hull. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (cell : LowCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hwsum : (∑ v, w v) = 1)
    (hn : ∀ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) = ∑ v, w v * ((cell.parameters v).point j : ℝ))
    (htag : ∀ v, (cell.parameters v).ProjectionContains
      (Y.columnAbsRatio 2 2 2 ^ (p - 1))) : False := by
  let S : ℝ := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let L : ℝ := lowTrialLine (1 / (p - 1))
  let R : ℝ := (L - sharpReciprocal p) * (S - 1)
  let n (v : Fin cell.vertexCount) (j : Fin 3) : ℝ := ((cell.parameters v).point j : ℝ)
  let e (v : Fin cell.vertexCount) (j : Fin 4) : ℝ := ((cell.parameters v).e j : ℝ)
  let u (v : Fin cell.vertexCount) : ℝ := ((cell.parameters v).u : ℝ)
  let B (v : Fin cell.vertexCount) : ℝ := (∑ j, e v j) + u v
  let E (j : Fin 4) : ℝ := ∑ v, w v * e v j
  let U : ℝ := ∑ v, w v * u v
  have hP (v : Fin cell.vertexCount) : (cell.parameters v).Admissible :=
    (LowParameters.check_sound (cell.bindings v 0)).1
  have hE (j : Fin 4) : 0 ≤ E j :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hw0 v)
      (((cell.parameters v).bonus_real_nonneg (hP v)).1 j))
  have hU : 0 ≤ U :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hw0 v)
      ((cell.parameters v).bonus_real_nonneg (hP v)).2)
  have hstrict (v : Fin cell.vertexCount) : Y.lowVertexPrimal (cell.parameters v) <
      (2 - L) * (∑ j : Fin 3, n v j) + L + B v + R := by
    have h := Y.low_vertex_primal_strict hp hp3 hw hD0 hD1 hT hhead (cell.parameters v)
      (cell.rows v) (cell.bindings v) (cell.rowChecks v) (htag v)
    simpa only [L, n, B, e, u, R, S, add_assoc] using h
  have hs : S = ∑ v, w v * (∑ j : Fin 3, n v j) :=
    Y.original_vertex_size_identity w n hn
  have hbonus : (∑ v, w v * B v) = (∑ j : Fin 4, E j) + U := by
    simp only [B, E, U, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hreserve : (∑ v, w v * R) = R := by rw [← Finset.sum_mul, hwsum, one_mul]
  have htarget : (∑ v, w v * ((2 - L) * (∑ j : Fin 3, n v j) + L + B v + R)) =
      (2 - sharpReciprocal p) * S + sharpReciprocal p + (∑ j : Fin 4, E j) + U := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hm := original_vertex_target_mix w (fun v => ∑ j : Fin 3, n v j) B L hwsum
    simp only [mul_add, Finset.sum_add_distrib] at hm
    rw [← hs, hbonus] at hm
    rw [hreserve, hbonus]
    dsimp only [R]
    linarith only [hm]
  have hmix : Y.mainTActualScore (fun j => (cell.theta j : ℝ)) E U =
      ∑ v, w v * Y.lowVertexPrimal (cell.parameters v) := by
    rw [Y.main_actual_vertex_identity w n u e (fun j => (cell.theta j : ℝ)) hwsum hn]
    apply Finset.sum_congr rfl
    intro v _
    rw [cell.vertex_coefficient_identity Y v]
  have hupper := original_finite_strict_weighted_bounds w
    (fun v => Y.lowVertexPrimal (cell.parameters v))
    (fun v => (2 - L) * (∑ j : Fin 3, n v j) + L + B v + R) hw0 hwsum hstrict
  rw [← hmix, htarget] at hupper
  have hlabel (m : Fin 3) : Y.HasColumnLabel m m := by
    fin_cases m
    · exact Or.inl hD0
    · exact Or.inl hD1
    · exact Or.inr hT
  have hheads (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    fin_cases m
    · have hd := hD0.1
      have ht0 := ht.1 0
      change 0 < Y.inputs 0 0 at ht0
      linarith only [hd, ht0]
    · have hd := hD1.1
      have ht1 := ht.1 1
      change 0 < Y.inputs 1 1 at ht1
      linarith only [hd, ht1]
    · exact hhead
  have hlower := Y.main_t_support_ge_actual_target hp (fun j => (cell.theta j : ℝ)) E U
    hE hU hw hlabel hheads hD0 hD1 hT
  exact (not_lt_of_ge hlower) hupper
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
