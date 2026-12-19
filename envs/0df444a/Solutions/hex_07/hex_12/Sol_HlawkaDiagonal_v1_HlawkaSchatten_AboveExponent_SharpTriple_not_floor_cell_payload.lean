-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.not_floor_cell_payload
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:48:24.54777+00:00
-- url     : https://prove2.me/submissions/a358bb53-4425-4369-b69a-dfc5c0f93957

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_0b.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorMixture
import Definitions.hex_05.hex_90.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_2d.hex_44.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDColumnPairForms
import Definitions.hex_e5.hex_94.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualArgumentDomains
import Definitions.hex_c4.hex_f5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualRows
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
import Theorems.hex_b9.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorCellPayload_mixed_coefficients_nonneg
import Theorems.hex_08.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorCellPayload_theta_real_cap
import Theorems.hex_a2.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorCellPayload_xyz_real_nonneg
import Theorems.hex_35.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_floorKnotT_reciprocal
import Theorems.hex_cc.hex_03.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_main_floor_adjacent_fee
import Theorems.hex_5e.hex_b8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_main_floor_knot_orders
import Theorems.hex_f8.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_mixed_floor_knot_strict
import Theorems.hex_ba.hex_ad.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_column_pair_forms
import Theorems.hex_ce.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_column_pair_upper
import Theorems.hex_77.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_nat_both_endpoint_domains
import Theorems.hex_d6.hex_46.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_nat_power_rows_fin
import Theorems.hex_6a.hex_1b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_budget
import Theorems.hex_5d.hex_95.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_column_identity
import Theorems.hex_4e.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_common_order
import Theorems.hex_a8.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_input_le_one
import Theorems.hex_7c.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_nonneg
import Theorems.hex_6d.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_unit_bonus
import Theorems.hex_e8.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_sum_eq_original_target
import Theorems.hex_c2.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_floor_full_two_knot_lower
import Theorems.hex_27.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_main_actual_reciprocal_knots
import Theorems.hex_2c.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_main_adjacent_reciprocal_order
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_9e.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_target_upper
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor Checks.MainLow
/-- All paid vertex rows give strict full-knot support after the actual same-length reconstruction. -/
private theorem SharpTriple.floor_cell_knot_support {p : ℝ} (Y : SharpTriple p)
    (cell : FloorCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
    (k : Fin 5)
    (hdom : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddFloorFunctional (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) (fun i => (cell.xyz i:ℝ))
      (∑ v,w v*((cell.parameters v).d:ℝ)) (∑ v,w v*((cell.parameters v).e:ℝ))
      (∑ v,w v*((cell.parameters v).f:ℝ)) (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ)
      ((mainKnotFee floorKnotG k:ℝ)*dddFeeShape (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
        (fun i => (cell.xyz i:ℝ))) Y.floorPowerRows <
    (2-(curveKnotL k:ℝ))*(∑ j,_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))+(curveKnotL k:ℝ)+
      (∑ v,w v*((cell.parameters v).e:ℝ))+(∑ v,w v*((cell.parameters v).f:ℝ)) := by
  have h := mixed_floor_knot_strict cell.parameters (fun v => cell.rows v k) cell.xyz
    cell.sameXYZ k (fun v => cell.bindings v k) (fun v => cell.rowChecks v k)
    w (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) hw0 hw hn Y.floorNatPowerRows hdom
  simpa only [SharpTriple.floor_nat_power_rows_fin] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor Checks.MainLow
/-- No finite row, actual pair form, domain, angular sign, bonus or transport remains an oracle. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (cell : FloorCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hwsum : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) : False := by
  obtain ⟨j,a,b,ha,hb,hab,ht,hcurve,hrec⟩ := main_actual_reciprocal_knots hp hp4
  let n (i : Fin 3) : ℝ := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)
  let x (i : Fin 3) : ℝ := (cell.xyz i:ℝ)
  let d : ℝ := ∑ v,w v*((cell.parameters v).d:ℝ)
  let e : ℝ := ∑ v,w v*((cell.parameters v).e:ℝ)
  let f : ℝ := ∑ v,w v*((cell.parameters v).f:ℝ)
  let ell : ℝ := sharpReciprocal p
  let t0 : ℝ := 1/(curveKnotS (curveNext j):ℝ)
  let t1 : ℝ := 1/(curveKnotS j.castSucc:ℝ)
  let L0 : ℝ := (curveKnotL (curveNext j):ℝ)
  let L1 : ℝ := (curveKnotL j.castSucc:ℝ)
  let g0 : ℝ := (floorKnotG (curveNext j):ℝ)
  let g1 : ℝ := (floorKnotG j.castSucc:ℝ)
  let fee0 : ℝ := (mainKnotFee floorKnotG (curveNext j):ℝ)
  let fee1 : ℝ := (mainKnotFee floorKnotG j.castSucc:ℝ)
  let pairs (i : Fin 3) : ℝ := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)
  let y := Y.floorPowerRows
  change 1/(p-1)=a*t0+b*t1 at ht
  change ell ≤ a*L0+b*L1 at hrec
  have hk := main_floor_knot_orders j
  have hL : L0 ≤ L1 := hk.2.2.2.1
  have hell1 : sharpReciprocal p ≤ (curveKnotL j.castSucc:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hL ha
    have heq : a*L1+b*L1=L1 := by rw [← add_mul,hab,one_mul]
    linarith only [hrec,hm,heq]
  have hdom := Y.floor_nat_both_endpoint_domains hp hw hD j hell1
  have hu0 := Y.floor_cell_knot_support cell w hw0 hwsum hn (curveNext j) hdom.1
  have hu1 := Y.floor_cell_knot_support cell w hw0 hwsum hn j.castSucc hdom.2
  simp only [floorKnotT_reciprocal] at hu0 hu1
  have hsign := cell.mixed_coefficients_nonneg w hw0
  have horder := main_adjacent_reciprocal_order j
  have hfees := main_floor_adjacent_fee j
  have hp0 (i : Fin 3) : y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i := by
    rw [← ht]
    have h := (Y.ddd_column_pair_forms hp i (hw i) (hD i)).1
    rw [← Y.floor_rows_column_identity i] at h
    simpa only [dddFloorColumnArgs,Matrix.cons_val_zero,Matrix.cons_val_one,y,n,pairs] using h
  have hp1 (i : Fin 3) :
      n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i := by
    rw [← ht]
    have h := (Y.ddd_column_pair_forms hp i (hw i) (hD i)).2
    rw [← Y.floor_rows_column_identity i] at h
    simpa only [dddFloorColumnArgs,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,y,n,pairs] using h
  have hmass (q : Fin 4) : 1 ≤ ∑ i,y i q^(1+(a*t0+b*t1)) := by
    rw [← ht]
    exact Y.floor_rows_unit_bonus hp hw hD q
  have hlo := floor_full_two_knot_lower n x pairs y ha hb hab hk.1 hk.2.2.1 hk.2.1
    (cell.xyz_real_nonneg w hw0 hwsum) (cell.theta_real_cap w hw0 hwsum (curveNext j))
    (cell.theta_real_cap w hw0 hwsum j.castSucc) (fun i => (Y.input_pos i).le)
    (Y.floor_rows_nonneg hp hw hD) (Y.floor_rows_input_le_one hp hw hD)
    horder.1 horder.2.le hp0 hp1 (fun i => Y.ddd_column_pair_upper hp i (hw i) (hD i))
    hfees.1 hfees.2 hsign.1 hsign.2.1 hsign.2.2 hL hrec
    (Y.floor_rows_budget hp hw hD) (Y.floor_rows_common_order hp hw hD) (hmass 2) (hmass 3)
  let F0 := dddFloorFunctional n x d e f t0 L0 g0 (fee0*dddFeeShape n x) y
  let F1 := dddFloorFunctional n x d e f t1 L1 g1 (fee1*dddFeeShape n x) y
  let S := ∑ i,n i
  let T0 := (2-L0)*S+L0+e+f
  let T1 := (2-L1)*S+L1+e+f
  have hup : a*F0+b*F1<a*T0+b*T1 := by
    have hh := original_finite_strict_weighted_bounds (![a,b]:Fin 2 → ℝ)
      (![F0,F1]:Fin 2 → ℝ) (![T0,T1]:Fin 2 → ℝ)
      (by intro i;fin_cases i;exact ha;exact hb)
      (by simpa [Fin.sum_univ_two] using hab)
      (by intro i;fin_cases i;exact hu0;exact hu1)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hh
  have hS : 1 ≤ S := by
    simpa only [S,n,Fin.sum_univ_three,inputSizeSum] using Y.input_sum_gt_one.le
  have htarget := two_knot_target_upper (E:=e+f) hab hS hrec
  have hpair : (∑ i,pairs i)=(2-ell)*S+ell := by
    simpa only [pairs,S,n,Fin.sum_univ_three,inputSizeSum,ell] using Y.pair_sum_eq_original_target
  change (∑ i,pairs i)+e+f ≤ a*F0+b*F1 at hlo
  have htarget' : a*T0+b*T1 ≤ (2-ell)*S+ell+(e+f) := by
    simpa only [T0,T1,add_assoc] using htarget
  rw [hpair] at hlo
  linarith only [hlo,hup,htarget']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
