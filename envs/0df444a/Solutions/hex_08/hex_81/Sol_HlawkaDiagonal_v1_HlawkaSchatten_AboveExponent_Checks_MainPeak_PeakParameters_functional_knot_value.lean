-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak.PeakParameters.functional_knot_value
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:56:26.479181+00:00
-- url     : https://prove2.me/submissions/945aab73-0346-4f1d-9627-6d9e100ad76a

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_91.hex_3f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFunctional
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
import Theorems.hex_5e.hex_65.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_floor_plain_power
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
private theorem peak_knot_t_pos (k : Fin 5) : 0<floorKnotT k := by
  fin_cases k <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, floorKnotT,mainKnotK,mainKnotR]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
/-- The real coefficient is the exact recorded g=L coefficient at all5knots. -/
private theorem PeakParameters.realC_knot (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    P.realC (curveKnotL k:ℝ) j i=(P.C k j i:ℝ) := by
  have hfin3_01 : (0 : Fin 3) ≠ 1 := by decide
  have hfin3_02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin3_10 : (1 : Fin 3) ≠ 0 := by decide
  have hfin3_12 : (1 : Fin 3) ≠ 2 := by decide
  have hfin3_20 : (2 : Fin 3) ≠ 0 := by decide
  have hfin3_21 : (2 : Fin 3) ≠ 1 := by decide
  have hfin4_01 : (0 : Fin 4) ≠ 1 := by decide
  have hfin4_02 : (0 : Fin 4) ≠ 2 := by decide
  have hfin4_03 : (0 : Fin 4) ≠ 3 := by decide
  have hfin4_10 : (1 : Fin 4) ≠ 0 := by decide
  have hfin4_12 : (1 : Fin 4) ≠ 2 := by decide
  have hfin4_13 : (1 : Fin 4) ≠ 3 := by decide
  have hfin4_20 : (2 : Fin 4) ≠ 0 := by decide
  have hfin4_21 : (2 : Fin 4) ≠ 1 := by decide
  have hfin4_23 : (2 : Fin 4) ≠ 3 := by decide
  have hfin4_30 : (3 : Fin 4) ≠ 0 := by decide
  have hfin4_31 : (3 : Fin 4) ≠ 1 := by decide
  have hfin4_32 : (3 : Fin 4) ≠ 2 := by decide
  have hmk3_2 : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
  have hmk4_2 : (⟨2, by decide⟩ : Fin 4) = (2 : Fin 4) := rfl
  have hmk4_3 : (⟨3, by decide⟩ : Fin 4) = (3 : Fin 4) := rfl
  fin_cases j <;> fin_cases i <;>
    norm_num [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, hfin4_01, hfin4_02, hfin4_03, hfin4_10, hfin4_12, hfin4_13, hfin4_20, hfin4_21, hfin4_23, hfin4_30, hfin4_31, hfin4_32, hmk3_2, hmk4_2, hmk4_3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.realC,dddCoefficient,PeakParameters.C,PeakParameters.theta,
      Rat.cast_mul,Rat.cast_sub]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
private theorem PeakParameters.multiplier_cast (P : PeakParameters) (k : Fin 5) (i : Fin 3) :
    (P.multiplier k i:ℝ)=floorKnotT k*(P.d i:ℝ)+1/10 := by
  fin_cases k <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.multiplier,floorKnotT,mainKnotK,mainKnotR,curveKnotS,
    Rat.cast_add,Rat.cast_div] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
/-- The original two capped modes and last plain discount retain their complete values, including y=0. -/
private theorem PeakParameters.scalar_knot_value (P : PeakParameters) (k : Fin 5)
    (j : Fin 4) (i : Fin 3) (y : ℝ) (hy : 0 ≤ y) :
    (P.scalar k j i).value y=P.scalarFunctional (floorKnotT k) (curveKnotL k:ℝ)
      (peakKnotBeta k:ℝ) i j y := by
  have hpow := ddd_floor_plain_power (peak_knot_t_pos k) hy
  dsimp only [floorKnotT] at hpow
  by_cases hi : i=2 <;> by_cases hj : j=0 <;>
    simp [PeakParameters.scalar,RequestSignature.value,plainValue,cappedValue,
      PeakParameters.scalarFunctional,PeakParameters.bonusFunctional,hi,hj,
      P.realC_knot,P.multiplier_cast,floorKnotT,Rat.cast_mul,Rat.cast_sub] <;>
    (try rw [← hpow]) <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
/-- All four scalar children and their original per-column multiplier offset are retained. -/
private theorem PeakParameters.branch_knot_value (P : PeakParameters) (k : Fin 5) (i : Fin 3)
    (y : ℕ → ℝ) (hy : ∀ j : Fin 4,0 ≤ y j.val) :
    (P.branch k i).value y=P.dFunctional (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) i y := by
  have hsucc : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have h0 := P.scalar_knot_value k 0 i (y 0) (hy 0)
  have h1 := P.scalar_knot_value k 1 i (y 1) (hy 1)
  have h2 := P.scalar_knot_value k 2 i (y 2) (hy 2)
  have h3 := P.scalar_knot_value k 3 i (y 3) (hy 3)
  norm_num [hsucc, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.branch,BranchSignature.value,PeakParameters.dFunctional,h0,h1,h2,h3,
    P.multiplier_cast,Finset.sum_range_succ,Fin.sum_univ_succ,Rat.cast_mul] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor
/-- The exact full literal row equals the full original real peak functional on every original input. -/
theorem _root_.solution (P : PeakParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ) (hy : ∀ (i : Fin 3) (j : Fin 4),0 ≤ y i.val j.val) :
    (P.expectedSignature k).value floorChoose y=
      P.functional (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) (P.fee k:ℝ) y := by
  have h0 := P.branch_knot_value k 0 (y 0) (hy 0)
  have h1 := P.branch_knot_value k 1 (y 1) (hy 1)
  have h2 := P.branch_knot_value k 2 (y 2) (hy 2)
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.expectedSignature,RowSignature.value,floorChoose,
    PeakParameters.functional,h0,h1,h2,Finset.sum_range_succ,Fin.sum_univ_succ] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
