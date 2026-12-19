-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.t_column_score_le_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:01:55.265982+00:00
-- url     : https://prove2.me/submissions/4b111f7a-a3db-4c28-b4fc-01dcbc146c89

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_9f.hex_1a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionConvexity
import Definitions.hex_11.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpoints
import Definitions.hex_53.hex_c2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTEndpointTransport
import Definitions.hex_0a.hex_04.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTProjection
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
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
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_56.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_projected_domains
import Theorems.hex_96.hex_cd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_projection_diagonal
import Theorems.hex_f8.hex_27.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_reconstruct
import Theorems.hex_ad.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionScore_le_endpoints
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
private theorem three_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.tColumnThreeRatios i m j ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := Y.column_head_domains hp i m true hw hT (fun _ => hhead)
  fin_cases j
  · change Y.columnTotalRatio i m ∈ Set.Icc (0 : ℝ) 1
    exact ⟨hd.2.1, (hd.2.2.2 rfl).1⟩
  · change Y.columnAbsRatio i m (projectionNext i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2.2.1 _
  · change Y.columnAbsRatio i m (projectionPrev i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2.2.1 _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem projected_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.tColumnThreeProjected i m j ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := Y.t_column_projected_domains hp i m hT hw hhead
  fin_cases j
  · change Y.tProjectedTotal i m ∈ Set.Icc (0 : ℝ) 1
    exact hd.1
  · change Y.tProjectedInput i m (projectionNext i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2 _
  · change Y.tProjectedInput i m (projectionPrev i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2 _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original SAME-column actual score equals its projected score at the actual diagonal. -/
private theorem SharpTriple.t_column_actual_score_eq {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (C e : Fin 3 → ℝ) (diag : ℝ) :
    Y.tColumnActualScore i m C e diag =
      tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag
        (Y.columnAbsRatio i m i) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hr := Y.t_column_projection_diagonal hp i m hT hw hhead
  have hcurve (j : Fin 3) :
      tProjectionCurve (p - 1) (Y.tColumnThreeProjected i m j) (Y.columnAbsRatio i m i) =
        Y.tColumnThreeRatios i m j :=
    tProjectionCurve_reconstruct hs (three_domains hp Y i m hT hw hhead j).1 hr.2
  simp only [SharpTriple.tColumnActualScore, tProjectionScore, hcurve]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hd := three_domains hp Y i m hT hw hhead j
  have hpow : Y.tColumnThreeRatios i m j ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hd.1 hd.2 hp0.le
  rw [min_eq_right hpow]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Original endpoint maxima bound the SAME actual T score, with no projected unit-row premise. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m)
    (C e : Fin 3 → ℝ) (diag : ℝ) (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hinterval : Y.columnAbsRatio i m i ∈ Set.Icc lo hi) :
    Y.tColumnActualScore i m C e diag ≤
      max (tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag lo)
        (tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag hi) := by
  have hs : 1 ≤ p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hp1 : 1 ≤ p := by linarith only [two_lt_criticalExponent, hp]
  rw [Y.t_column_actual_score_eq hp i m hT hw hhead C e diag]
  exact tProjectionScore_le_endpoints hs hp1 (projected_domains hp Y i m hT hw hhead)
    hC he hlo hhi hinterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
