-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak.mixed_peak_knot_strict
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:00:33.50154+00:00
-- url     : https://prove2.me/submissions/d9b0a14a-760a-4d75-b2f2-71fc7d045820

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_91.hex_3f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFunctional
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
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
import Theorems.hex_e9.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakParameters_functional_checked_support
import Theorems.hex_3c.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeak_PeakParameters_functional_eq_ddd
import Theorems.hex_48.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_finite_strict_weighted_bounds
import Theorems.hex_64.hex_6a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_fee_shape
import Theorems.hex_db.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_peak_functional
import Theorems.hex_b6.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_peak_target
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
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor Checks.Support
private theorem PeakParameters.target_cast (P : PeakParameters) (k : Fin 5) :
    ((P.expectedSignature k).target:ℝ)=(2-(curveKnotL k:ℝ))*(∑ j : Fin 3,(P.point j:ℝ))+
      (curveKnotL k:ℝ)+(∑ j : Fin 4,(P.e j:ℝ)) := by
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.expectedSignature,Fin.sum_univ_three,Fin.sum_univ_four,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor Checks.Support
private theorem PeakParameters.fee_cast (P : PeakParameters) (k : Fin 5) :
    (P.fee k:ℝ)=(mainKnotFee curveKnotL k:ℝ)*
      dddFeeShape (fun j => (P.point j:ℝ)) (fun i => (P.xyz i:ℝ)) := by
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, PeakParameters.fee,dddFeeShape,Fin.sum_univ_three,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor Checks.Support
/-- Original finite checks strictly bound the full mixed score with all caps, betas and multipliers retained. -/
theorem _root_.solution {ι : Type*} [Fintype ι]
    (P : ι → PeakParameters) (rows : ι → Row) (xyz : Fin 3 → ℚ)
    (sameXYZ : ∀ v,(P v).xyz=xyz) (k : Fin 5)
    (hbind : ∀ v,(P v).check k (rows v)=true) (hcheck : ∀ v,(rows v).check=true)
    (w : ι → ℝ) (bar : Fin 3 → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((P v).point j:ℝ))=bar j) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddPeakFunctional bar (fun i => (xyz i:ℝ)) (fun i => ∑ v,w v*((P v).d i:ℝ))
      (fun j => ∑ v,w v*((P v).e j:ℝ)) (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ)
      ((mainKnotFee curveKnotL k:ℝ)*dddFeeShape bar (fun i => (xyz i:ℝ)))
      (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,bar j)+(curveKnotL k:ℝ)+(∑ j,∑ v,w v*((P v).e j:ℝ)) := by
  let n (v : ι) (j : Fin 3) : ℝ := ((P v).point j:ℝ)
  let d (v : ι) (i : Fin 3) : ℝ := ((P v).d i:ℝ)
  let e (v : ι) (j : Fin 4) : ℝ := ((P v).e j:ℝ)
  let x (i : Fin 3) : ℝ := (xyz i:ℝ)
  have hstrict (v : ι) :
      dddPeakFunctional (n v) x (d v) (e v) (floorKnotT k) (curveKnotL k:ℝ)
        (peakKnotBeta k:ℝ) ((P v).fee k:ℝ) (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,n v j)+(curveKnotL k:ℝ)+(∑ j,e v j) := by
    have h := PeakParameters.functional_checked_support (hbind v) (hcheck v) y hY
    rw [(P v).functional_eq_ddd,(P v).target_cast,sameXYZ v] at h
    exact h
  have hupper := original_finite_strict_weighted_bounds w _ _ hw0 hw hstrict
  have hmix := weighted_ddd_peak_functional w n d e bar x (fun v => ((P v).fee k:ℝ))
    (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) (fun i j => y i.val j.val) hw hn
  have htarget := weighted_ddd_peak_target w n e bar (curveKnotL k:ℝ) hw hn
  have hfee : (∑ v,w v*((P v).fee k:ℝ))=(mainKnotFee curveKnotL k:ℝ)*dddFeeShape bar x := by
    have hv (v : ι) : ((P v).fee k:ℝ)=(mainKnotFee curveKnotL k:ℝ)*dddFeeShape (n v) x := by
      simpa only [sameXYZ v,n,x] using (P v).fee_cast k
    simp_rw [hv]
    calc
      _ = (mainKnotFee curveKnotL k:ℝ)*(∑ v,w v*dddFeeShape (n v) x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [weighted_ddd_fee_shape w n bar x hn]
  rw [hmix,htarget,hfee] at hupper
  exact hupper
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
