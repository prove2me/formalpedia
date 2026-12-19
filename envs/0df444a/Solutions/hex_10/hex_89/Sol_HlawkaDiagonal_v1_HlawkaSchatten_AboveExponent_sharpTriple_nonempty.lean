-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpTriple_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:14:15.659807+00:00
-- url     : https://prove2.me/submissions/8403b239-103f-484a-97b8-b739c247a01c

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_03.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairGapSum_eq_cost
import Theorems.hex_00.hex_e8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_attained_total_one
import Theorems.hex_ae.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_cost_fin_three
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_5e.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tripleGap_eq_cost
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_70.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_neg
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
/-- Multiplication uses only a genuinely positive quotient denominator. -/
private theorem cost_eq_of_gapQuotient_eq {p ell : ℝ} (x y z : Fin 3 → ℝ)
    (hD : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z) (hq : gapQuotient p x y z = ell) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by
  have he := (div_eq_iff hD.ne').mp hq
  rw [pairGapSum_eq_cost, tripleGap_eq_cost] at he
  nlinarith only [he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem first_input_le_total {p ell : ℝ} (hell : ell < 1)
    (hcost : ∀ a b c : Fin 3 → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (x y z : Fin 3 → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by
  let w := x + y + z
  have hxy : -w + y = -(x + z) := by dsimp [w]; abel
  have hxz : -w + z = -(x + y) := by dsimp [w]; abel
  have ht : -w + y + z = -x := by dsimp [w]; abel
  have hnew := hcost (-w) y z
  unfold pairSizeSum inputSizeSum at hnew
  rw [ht] at hnew
  simp only [hxy, hxz, lpNorm_neg] at hnew
  unfold pairSizeSum inputSizeSum at heq
  by_contra h
  have hlt : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x := lt_of_not_ge h
  have hprod := mul_pos (sub_pos.mpr hell) (sub_pos.mpr hlt)
  dsimp [w] at hnew
  nlinarith only [hnew, heq, hprod]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- At actual equality the total is a largest member, without choosing an omission. -/
private theorem input_norms_le_total_of_cost_eq {p ell : ℝ} (hp : 1 < p) (hell : ell < 1)
    (hcost : ∀ a b c : Fin 3 → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (x y z : Fin 3 → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ∧ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by
  have hx := first_input_le_total hell hcost x y z heq
  have hyEq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) y x z =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) y x z + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + x + z) := by
    simpa only [pairSizeSum, inputSizeSum, add_comm, add_left_comm, add_assoc] using heq
  have hzEq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) z x y =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) z x y + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (z + x + y) := by
    simpa only [pairSizeSum, inputSizeSum, add_comm, add_left_comm, add_assoc] using heq
  have hy := first_input_le_total hell hcost y x z hyEq
  have hz := first_input_le_total hell hcost z x y hzEq
  have _hp0 : 0 < p := zero_lt_one.trans hp
  exact ⟨hx, by simpa only [add_comm, add_left_comm, add_assoc] using hy,
    by simpa only [add_comm, add_left_comm, add_assoc] using hz⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Such data exist at every finite exponent strictly above the critical exponent. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) : Nonempty (SharpTriple p) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  obtain ⟨x, y, z, hT, hD, hq, hx, hy, hz, hxy, hxz, hyz⟩ :=
    sharpReciprocal_attained_total_one hp
  have heq := cost_eq_of_gapQuotient_eq x y z hD hq
  have hbound := input_norms_le_total_of_cost_eq hp1 (sharpReciprocal_pos_and_lt_one hp).2
    (sharpReciprocal_cost_fin_three hp1) x y z heq
  have hnx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ≤ 1 := by simpa only [hT] using hbound.1
  have hny : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ≤ 1 := by simpa only [hT] using hbound.2.1
  have hnz : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z ≤ 1 := by simpa only [hT] using hbound.2.2
  let X : Fin 3 → Fin 3 → ℝ := ![x, y, z]
  have ht : stationarityTotal X = x + y + z := by
    simp [stationarityTotal, Fin.sum_univ_three, X]
  have hb0 : stationarityPair X 0 = y + z := by rw [stationarityPair, ht]; dsimp [X]; abel
  have hb1 : stationarityPair X 1 = x + z := by rw [stationarityPair, ht]; dsimp [X]; abel
  have hb2 : stationarityPair X 2 = x + y := by rw [stationarityPair, ht]; dsimp [X]; abel
  refine ⟨⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ht]
    exact hT
  · intro i
    fin_cases i
    · simpa [X] using hx
    · simpa [X] using hy
    · simpa [X] using hz
  · intro i
    fin_cases i
    · change 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X 0)
      rw [hb0]
      exact hyz
    · change 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X 1)
      rw [hb1]
      exact hxz
    · change 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X 2)
      rw [hb2]
      exact hxy
  · intro i
    fin_cases i
    · simpa [X] using hnx
    · simpa [X] using hny
    · simpa [X] using hnz
  · have hs : 1 < inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
      rw [tripleGap_eq_cost, hT] at hD
      linarith
    simpa [X] using hs
  · simpa [X, stationarityTotal, Fin.sum_univ_three] using heq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
