-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_floor_functional
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:37.765009+00:00
-- url     : https://prove2.me/submissions/4a8cfa80-2700-4dda-ab7e-460db41ae012

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_0b.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorMixture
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
import Theorems.hex_7f.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_coefficient
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- Bonus coefficients use exactly the same weights as the own lengths. -/
private theorem weighted_ddd_floor_bonus {ι : Type*} [Fintype ι] (w e f : ι → ℝ) (j : Fin 4) :
    (∑ v,w v*dddFloorBonus (e v) (f v) j)=
      dddFloorBonus (∑ v,w v*e v) (∑ v,w v*f v) j := by
  fin_cases j <;> simp [dddFloorBonus]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- Every scalar child commutes with the same mixture BEFORE any pair interpolation. -/
private theorem weighted_ddd_floor_scalar {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (d e f : ι → ℝ) (t L g : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j)
    (i : Fin 3) (j : Fin 4) (y : ℝ) :
    (∑ v,w v*dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j y)=
      dddFloorScalar bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v) t L g i j y := by
  have hc := weighted_ddd_coefficient w n bar xyz g hw hn j i
  have he := weighted_ddd_floor_bonus w e f j
  have hd : (∑ v,w v*(t*d v+1/20))=t*(∑ v,w v*d v)+1/20 := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hw,one_mul]
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℝ => z+1/20)
    apply Finset.sum_congr rfl
    intro v _
    ring
  dsimp only [dddFloorScalar]
  calc
    _ = (∑ v,w v*dddCoefficient (n v) xyz g j i)*y^t+
        (∑ v,w v*dddFloorBonus (e v) (f v) j)*y*y^t-
        (if j=0 then L else 2-L)*(∑ v,w v*(t*d v+1/20))*y := by
      simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hc,he,hd];ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- The complete scalar forest, all three common offsets and the fee share one length mixture. -/
theorem _root_.solution {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (d e f fee : ι → ℝ)
    (t L g : ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddFloorFunctional (n v) xyz (d v) (e v) (f v) t L g (fee v) y)=
      dddFloorFunctional bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v)
        t L g (∑ v,w v*fee v) y := by
  have hd : (∑ v,w v*(2*(t*d v+1/20)))=2*(t*(∑ v,w v*d v)+1/20) := by
    calc
      _ = 2*t*(∑ v,w v*d v)+(2/20)*(∑ v,w v) := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hw];ring
  have hsum {κ : Type} [Fintype κ] (A : ι → ℝ) (B : ι → κ → ℝ) :
      (∑ v,w v*(A v+∑ j,B v j))=(∑ v,w v*A v)+∑ j,∑ v,w v*B v j := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i : Fin 3) :
      (∑ v,w v*(2*(t*d v+1/20)+∑ j : Fin 4,
        dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j)))=
      2*(t*(∑ v,w v*d v)+1/20)+∑ j : Fin 4,
        dddFloorScalar bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v) t L g i j (y i j) := by
    rw [hsum (fun v => 2*(t*d v+1/20))
      (fun v (j : Fin 4) => dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j)),hd]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact weighted_ddd_floor_scalar w n bar xyz d e f t L g hw hn i j (y i j)
  change (∑ v,w v*(fee v+∑ i : Fin 3,_))=(∑ v,w v*fee v)+∑ i : Fin 3,_
  rw [hsum fee (fun v (i : Fin 3) => 2*(t*d v+1/20)+∑ j : Fin 4,
    dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hi i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
