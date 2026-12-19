-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.input_gt_floor38
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:02:40.518151+00:00
-- url     : https://prove2.me/submissions/2ace0549-105c-4dc2-9b8c-4cdab6c0ed6a

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_05.hex_90.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ca.hex_4d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualDomain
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
import Theorems.hex_88.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_MainFloorDomain_exists_original_hull
import Theorems.hex_43.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_reindexed
import Theorems.hex_b4.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_floor_actual_domain
import Theorems.hex_07.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_not_floor_cell_payload
import Theorems.hex_d7.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_three_norms_ordered_permutation
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor
/-- Every failed original .38floor in true own-norm order enters one of the complete closed hulls. -/
private theorem SharpTriple.ordered_input_gt_floor38 {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (h01 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0))
    (h12 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1)) :
    (19/50:ℝ)<_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) := by
  by_contra hnot
  have hd := Y.main_floor_actual_domain hp hp4 hw hD h01 h12 (le_of_not_gt hnot)
  obtain ⟨c,w,hw0,hs,hn⟩ := hd.exists_original_hull
  exact Y.not_floor_cell_payload hp hp4 hw hD (floorCellPayloads c) w hw0 hs hn
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor
/-- True simultaneous permutation discharges the norm order while preserving every actual D column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) : (19/50:ℝ)<_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) := by
  obtain ⟨e,h12,h01⟩ := three_norms_ordered_permutation (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
  obtain ⟨Z,hinputs,hn,hpairs,hheads,htotal,hZD,hZT⟩ := Y.exists_reindexed e
  have hwZ (j : Fin 3) : 0<stationarityTotal Z.inputs j := by rw [htotal];exact hw (e j)
  have hDZ (j : Fin 3) : Z.IsDColumn j j := (hZD j j).2 (hD (e j))
  have ho1 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 0) := by rw [hn,hn];exact h01
  have ho2 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 2) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 1) := by rw [hn,hn];exact h12
  have hmin (j : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 2) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs j) := by
    fin_cases j
    · exact ho2.trans ho1
    · exact ho2
    · exact le_rfl
  have h := (Z.ordered_input_gt_floor38 hp hp4 hwZ hDZ ho1 ho2).trans_le (hmin (e.symm i))
  rwa [hn,e.apply_symm_apply] at h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
