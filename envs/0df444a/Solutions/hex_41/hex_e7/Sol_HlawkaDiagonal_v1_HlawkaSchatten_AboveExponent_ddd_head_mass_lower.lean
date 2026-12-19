-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.ddd_head_mass_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:45.98982+00:00
-- url     : https://prove2.me/submissions/8df2071a-89cb-4442-9808-fbd1fba562d1

import Definitions.hex_6c.hex_b2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_DDDAngularAlgebra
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
open scoped BigOperators
private theorem ddd_weight_power_sum_lower {ell q : ℝ} (hl0 : 0 ≤ ell) (hl1 : ell ≤ 1)
    (hq : 1 ≤ q) : 6-2*ell ≤ ∑ h : Fin 4, dddCharges ell h ^ q := by
  have hA1 : 1 ≤ 2-ell := by linarith only [hl1]
  have hc := (convexOn_rpow hq).2 hl0 (by linarith only [hl1] : 0 ≤ 2-ell)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1/2 : ℝ)*ell+(1/2)*(2-ell)=1 by ring,Real.one_rpow] at hc
  have ha := Real.self_le_rpow_of_one_le hA1 hq
  norm_num [dddCharges,Fin.sum_univ_succ]
  nlinarith only [hc,ha]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Set
open scoped BigOperators
theorem _root_.solution {ell q : ℝ} (hl0 : 0 ≤ ell) (hl1 : ell ≤ 1)
    (hq : 1 ≤ q) (z : Fin 3 → ℝ) (y : Fin 4 → Fin 3 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ h i, 0 ≤ y h i)
    (hcap : ∀ h i, dddCharges ell h * y h i ≤ 1)
    (hbudget : ∀ i, ∑ h : Fin 4, dddCharges ell h * y h i = 2)
    (hmass : ∀ h, ∑ i : Fin 3, z i * y h i ^ q = 1) :
    3-ell ≤ ∑ i : Fin 3, z i := by
  have hw (h : Fin 4) : 0 ≤ dddCharges ell h := by
    fin_cases h <;> simp only [dddCharges,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_fin_one] <;> linarith only [hl0,hl1]
  have hpower (h : Fin 4) :
      (∑ i : Fin 3, z i * (dddCharges ell h*y h i)^q) = dddCharges ell h^q := by
    have he (i : Fin 3) : z i*(dddCharges ell h*y h i)^q =
        dddCharges ell h^q*(z i*y h i^q) := by
      rw [Real.mul_rpow (hw h) (hy h i)]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum,hmass h,mul_one]
  have hpoint (i : Fin 3) : (∑ h : Fin 4, (dddCharges ell h*y h i)^q) ≤ 2 := by
    calc
      _ ≤ ∑ h : Fin 4, dddCharges ell h*y h i :=
        Finset.sum_le_sum fun h _ => Real.rpow_le_self_of_le_one
          (mul_nonneg (hw h) (hy h i)) (hcap h i) hq
      _ = 2 := hbudget i
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpoint i) (hz i)
  have heq : (∑ i : Fin 3, z i*(∑ h : Fin 4, (dddCharges ell h*y h i)^q)) =
      ∑ h : Fin 4, dddCharges ell h^q := by
    calc
      _ = ∑ i : Fin 3, ∑ h : Fin 4, z i*(dddCharges ell h*y h i)^q := by
        simp_rw [Finset.mul_sum]
      _ = ∑ h : Fin 4, ∑ i : Fin 3, z i*(dddCharges ell h*y h i)^q := Finset.sum_comm
      _ = _ := by simp_rw [hpower]
  have htwo : (∑ i : Fin 3, z i*2) = 2*(∑ i : Fin 3, z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq,htwo] at hsum
  have hlo := ddd_weight_power_sum_lower hl0 hl1 hq
  linarith only [hlo,hsum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
