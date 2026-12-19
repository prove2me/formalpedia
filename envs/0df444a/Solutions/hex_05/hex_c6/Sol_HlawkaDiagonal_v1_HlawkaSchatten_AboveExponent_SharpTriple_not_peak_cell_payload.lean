-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.not_peak_cell_payload
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:04:31.917186+00:00
-- url     : https://prove2.me/submissions/c8aa0ae2-657c-44da-8b97-e949a3ef8e42

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_b2.hex_c4.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakBonusPayment
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
import Definitions.hex_35.hex_f6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakPayloads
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
import Theorems.hex_35.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_floorKnotT_reciprocal
import Theorems.hex_58.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakCellPayload_mixed_d_comparable
import Theorems.hex_c1.hex_8e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakCellPayload_mixed_d_nonneg
import Theorems.hex_d4.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakCellPayload_mixed_e_nonneg
import Theorems.hex_1e.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakCellPayload_theta_real_cap
import Theorems.hex_84.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakCellPayload_xyz_real_nonneg
import Theorems.hex_ee.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_main_peak_adjacent_fee
import Theorems.hex_69.hex_83.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_main_peak_adjacent_orders
import Theorems.hex_f3.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_main_peak_knot_t_mem
import Theorems.hex_21.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_mixed_peak_knot_strict
import Theorems.hex_e1.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_peak_real_discount_knot_le
import Theorems.hex_ba.hex_ad.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_column_pair_forms
import Theorems.hex_ce.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_column_pair_upper
import Theorems.hex_f5.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_comparable_angular_nonneg_of_pairwise
import Theorems.hex_77.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_nat_both_endpoint_domains
import Theorems.hex_d6.hex_46.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_nat_power_rows_fin
import Theorems.hex_5d.hex_95.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_column_identity
import Theorems.hex_a8.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_input_le_one
import Theorems.hex_7c.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_nonneg
import Theorems.hex_e8.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_sum_eq_original_target
import Theorems.hex_c7.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_peak_rows_column_budget
import Theorems.hex_8a.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_peak_rows_constant_angular_nonneg
import Theorems.hex_4f.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_peak_rows_discounted_unit_bonus
import Theorems.hex_27.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_main_actual_reciprocal_knots
import Theorems.hex_2c.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_main_adjacent_reciprocal_order
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_7f.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_full_two_knot_lower
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_9e.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_target_upper
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak Checks.MainFloor Checks.MainLow
/-- All paid original vertex rows retain strict full support after the SAME length/d/E mixture. -/
private theorem SharpTriple.peak_cell_knot_support {p : ℝ} (Y : SharpTriple p)
    (cell : PeakCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
    (k : Fin 5)
    (hdom : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddPeakFunctional (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) (fun i => (cell.xyz i:ℝ))
      (fun i => ∑ v,w v*((cell.parameters v).d i:ℝ))
      (fun h => ∑ v,w v*((cell.parameters v).e h:ℝ))
      (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ)
      ((mainKnotFee curveKnotL k:ℝ)*dddFeeShape (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
        (fun i => (cell.xyz i:ℝ))) Y.floorPowerRows <
    (2-(curveKnotL k:ℝ))*(∑ j,_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))+(curveKnotL k:ℝ)+
      (∑ h,∑ v,w v*((cell.parameters v).e h:ℝ)) := by
  have h := mixed_peak_knot_strict cell.parameters (fun v => cell.rows v k) cell.xyz
    cell.sameXYZ k (fun v => cell.bindings v k) (fun v => cell.rowChecks v k)
    w (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) hw0 hw hn Y.floorNatPowerRows hdom
  simpa only [SharpTriple.floor_nat_power_rows_fin] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak Checks.MainFloor Checks.MainLow
/-- No cap, finite check, domain, sign, pair form or transport remains an oracle. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (cell : PeakCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hwsum : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j))
    (hbeta : Y.pairUnit 2 2^p ≤ peakDiscountBeta peakDiscountC (1/(p-1))) : False := by
  obtain ⟨j,a,b,ha,hb,hab,ht,hcurve,hrec⟩ := main_actual_reciprocal_knots hp hp4
  let n (i : Fin 3) : ℝ := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)
  let x (i : Fin 3) : ℝ := (cell.xyz i:ℝ)
  let d (i : Fin 3) : ℝ := ∑ v,w v*((cell.parameters v).d i:ℝ)
  let E (h : Fin 4) : ℝ := ∑ v,w v*((cell.parameters v).e h:ℝ)
  let ell : ℝ := sharpReciprocal p
  let t0 : ℝ := 1/(curveKnotS (curveNext j):ℝ)
  let t1 : ℝ := 1/(curveKnotS j.castSucc:ℝ)
  let L0 : ℝ := (curveKnotL (curveNext j):ℝ)
  let L1 : ℝ := (curveKnotL j.castSucc:ℝ)
  let beta0 : ℝ := (peakKnotBeta (curveNext j):ℝ)
  let beta1 : ℝ := (peakKnotBeta j.castSucc:ℝ)
  let fee0 : ℝ := (mainKnotFee curveKnotL (curveNext j):ℝ)
  let fee1 : ℝ := (mainKnotFee curveKnotL j.castSucc:ℝ)
  let pairs (i : Fin 3) : ℝ := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i)
  let y := Y.floorPowerRows
  change 1/(p-1)=a*t0+b*t1 at ht
  change ell ≤ a*L0+b*L1 at hrec
  have hk := main_peak_adjacent_orders j
  have hL : L0 ≤ L1 := hk.2.1
  have hell1 : sharpReciprocal p ≤ (curveKnotL j.castSucc:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hL ha
    have heq : a*L1+b*L1=L1 := by rw [← add_mul,hab,one_mul]
    linarith only [hrec,hm,heq]
  have hdom := Y.floor_nat_both_endpoint_domains hp hw hD j hell1
  have hu0 := Y.peak_cell_knot_support cell w hw0 hwsum hn (curveNext j) hdom.1
  have hu1 := Y.peak_cell_knot_support cell w hw0 hwsum hn j.castSucc hdom.2
  simp only [floorKnotT_reciprocal] at hu0 hu1
  have horder := main_adjacent_reciprocal_order j
  have hfees := main_peak_adjacent_fee j
  have ht0 : t0 ∈ Set.Icc (4/13:ℝ) (24/41) := by
    simpa only [floorKnotT_reciprocal,t0] using main_peak_knot_t_mem (curveNext j)
  have ht1 : t1 ∈ Set.Icc (4/13:ℝ) (24/41) := by
    simpa only [floorKnotT_reciprocal,t1] using main_peak_knot_t_mem j.castSucc
  have hb0 : peakDiscountBeta peakDiscountC t0 ≤ beta0 := by
    simpa only [floorKnotT_reciprocal,t0,beta0] using peak_real_discount_knot_le (curveNext j)
  have hb1 : peakDiscountBeta peakDiscountC t1 ≤ beta1 := by
    simpa only [floorKnotT_reciprocal,t1,beta1] using peak_real_discount_knot_le j.castSucc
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
  have hmass (q : Fin 4) : 1 ≤ peakBonusValue (fun i => y i q) (a*t0+b*t1)
      (peakDiscountBeta peakDiscountC (a*t0+b*t1)) := by
    rw [← ht]
    exact Y.peak_rows_discounted_unit_bonus hp hw hD hbeta q
  have hPd : 0 ≤ ∑ i,d i*(1-y i 0) := by
    exact Y.ddd_comparable_angular_nonneg_of_pairwise hp hw hD d
      (cell.mixed_d_nonneg w hw0) (cell.mixed_d_comparable w hw0)
  have hell2 : ell<2 := by linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have hlo := peak_full_two_knot_lower n x d pairs E y ha hb hab hk.1 hk.2.2 hL
    (cell.xyz_real_nonneg w hw0 hwsum) (cell.theta_real_cap w hw0 hwsum (curveNext j))
    (cell.theta_real_cap w hw0 hwsum j.castSucc) (fun i => (Y.input_pos i).le)
    (Y.floor_rows_nonneg hp hw hD) (Y.floor_rows_input_le_one hp hw hD)
    ht0 ht1 horder.2.le hp0 hp1 (fun i => Y.ddd_column_pair_upper hp i (hw i) (hD i))
    hfees.1 hfees.2 (cell.mixed_e_nonneg w hw0) hrec hell2
    (Y.peak_rows_column_budget hp hw hD) (Y.peak_rows_constant_angular_nonneg hp hw hD)
    hPd hb0 hb1 hmass
  let F0 := dddPeakFunctional n x d E t0 L0 beta0 (fee0*dddFeeShape n x) y
  let F1 := dddPeakFunctional n x d E t1 L1 beta1 (fee1*dddFeeShape n x) y
  let S := ∑ i,n i
  let T0 := (2-L0)*S+L0+(∑ h,E h)
  let T1 := (2-L1)*S+L1+(∑ h,E h)
  have hup : a*F0+b*F1<a*T0+b*T1 := by
    have hh := original_finite_strict_weighted_bounds (![a,b]:Fin 2 → ℝ)
      (![F0,F1]:Fin 2 → ℝ) (![T0,T1]:Fin 2 → ℝ)
      (by intro i;fin_cases i;exact ha;exact hb)
      (by simpa [Fin.sum_univ_two] using hab)
      (by intro i;fin_cases i;exact hu0;exact hu1)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hh
  have hS : 1 ≤ S := by
    simpa only [S,n,Fin.sum_univ_three,inputSizeSum] using Y.input_sum_gt_one.le
  have htarget := two_knot_target_upper (E:=∑ h,E h) hab hS hrec
  have hpair : (∑ i,pairs i)=(2-ell)*S+ell := by
    simpa only [pairs,S,n,Fin.sum_univ_three,inputSizeSum,ell] using Y.pair_sum_eq_original_target
  change (∑ i,pairs i)+(∑ h,E h) ≤ a*F0+b*F1 at hlo
  have htarget' : a*T0+b*T1 ≤ (2-ell)*S+ell+(∑ h,E h) := htarget
  rw [hpair] at hlo
  linarith only [hlo,hup,htarget']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
