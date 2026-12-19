-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_attained_total_one
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:55:10.450585+00:00
-- url     : https://prove2.me/submissions/688edc3d-2f61-413b-8685-7851c7a174a3

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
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
import Theorems.hex_6a.hex_0f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairGapSum_eq_tripleGap_of_zero_input
import Theorems.hex_62.hex_8e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_attained
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_5e.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tripleGap_eq_cost
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_70.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_neg
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem pairGapSum_eq_tripleGap_of_zero_total {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (ht : x + y + z = 0) :
    _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z = _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hxy : x + y = -z := eq_neg_iff_add_eq_zero.mpr ht
  have hxz : x + z = -y := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      x + z + y = x + y + z := by abel
      _ = 0 := ht
  have hyz : y + z = -x := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      y + z + x = x + y + z := by abel
      _ = 0 := ht
  rw [pairGapSum_eq_cost, tripleGap_eq_cost, ht, lpNorm_zero hp0]
  simp only [pairSizeSum, inputSizeSum, hxy, hxz, hyz, lpNorm_neg]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem tripleGap_le_pairGapSum_of_zero_pair {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hpair : x + y = 0 ∨ x + z = 0 ∨ y + z = 0) :
    _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤ _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hxy := lpNorm_add hp.le x y
  have hxz := lpNorm_add hp.le x z
  have hyz := lpNorm_add hp.le y z
  rw [pairGapSum_eq_cost, tripleGap_eq_cost]
  unfold inputSizeSum pairSizeSum
  rcases hpair with h | h | h
  · have ht : x + y + z = z := by rw [h, zero_add]
    rw [ht, h, lpNorm_zero hp0]
    linarith
  · have ht : x + y + z = y := by
      calc
        x + y + z = (x + z) + y := by abel
        _ = y := by rw [h, zero_add]
    rw [ht, h, lpNorm_zero hp0]
    linarith
  · have ht : x + y + z = x := by
      calc
        x + y + z = x + (y + z) := by abel
        _ = x := by rw [h, add_zero]
    rw [ht, h, lpNorm_zero hp0]
    linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- A strict quotient below one has all seven actual vector lengths positive. -/
private theorem positive_lengths_of_gapQuotient_lt_one {p : ℝ} (hp : 1 < p)
    (x y z : Fin 3 → ℝ) (hD : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z)
    (hq : gapQuotient p x y z < 1) :
    0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z ∧
      0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) ∧
      0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg : _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
    simpa only [one_mul] using (div_lt_iff₀ hD).mp hq
  have hinput : ¬ (x = 0 ∨ y = 0 ∨ z = 0) := by
    intro hz
    exact (ne_of_lt hg) (pairGapSum_eq_tripleGap_of_zero_input hp x y z hz)
  have hpair : ¬ (x + y = 0 ∨ x + z = 0 ∨ y + z = 0) := by
    intro hz
    exact (not_le_of_gt hg) (tripleGap_le_pairGapSum_of_zero_pair hp x y z hz)
  have htotal : x + y + z ≠ 0 := by
    intro hz
    exact (ne_of_lt hg) (pairGapSum_eq_tripleGap_of_zero_total hp x y z hz)
  exact ⟨lpNorm_pos hp0 (fun h => hinput (Or.inl h)),
    lpNorm_pos hp0 (fun h => hinput (Or.inr (Or.inl h))),
    lpNorm_pos hp0 (fun h => hinput (Or.inr (Or.inr h))),
    lpNorm_pos hp0 (fun h => hpair (Or.inl h)),
    lpNorm_pos hp0 (fun h => hpair (Or.inr (Or.inl h))),
    lpNorm_pos hp0 (fun h => hpair (Or.inr (Or.inr h))), lpNorm_pos hp0 htotal⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- An actual sharp triple can be normalized by its positive total norm. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) :
    ∃ x y z : Fin 3 → ℝ, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) = 1 ∧
      0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ∧ gapQuotient p x y z = sharpReciprocal p ∧
      0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z ∧
      0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) ∧ 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨x, y, z, _hS, hD, hq⟩ := sharpReciprocal_attained hp
  have hlt : gapQuotient p x y z < 1 :=
    hq.trans_lt (sharpReciprocal_pos_and_lt_one hp).2
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, hT⟩ :=
    positive_lengths_of_gapQuotient_lt_one hp1 x y z hD hlt
  let t := 1 / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z)
  have ht : 0 < t := one_div_pos.mpr hT
  have hd : _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (t • x) (t • y) (t • z) =
      t * _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
    simp only [_root_.HlawkaSchatten.tripleGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  have hn : _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (t • x) (t • y) (t • z) =
      t * _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
    simp only [_root_.HlawkaSchatten.pairGapSum, _root_.HlawkaSchatten.pairGap, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    ring
  have hscale (v : Fin 3 → ℝ) (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (t • v) := by
    rw [lpNorm_smul hp0, abs_of_pos ht]
    exact mul_pos ht hv
  refine ⟨t • x, t • y, t • z, ?_, ?_, ?_,
    hscale x hx, hscale y hy, hscale z hz, ?_, ?_, ?_⟩
  · rw [← smul_add, ← smul_add, lpNorm_smul hp0, abs_of_pos ht]
    exact one_div_mul_cancel hT.ne'
  · rw [hd]
    exact mul_pos ht hD
  · calc
      gapQuotient p (t • x) (t • y) (t • z) = gapQuotient p x y z := by
        unfold gapQuotient
        rw [hn, hd]
        field_simp [ht.ne', hD.ne']
      _ = sharpReciprocal p := hq
  · simpa only [smul_add] using hscale (x + y) hxy
  · simpa only [smul_add] using hscale (x + z) hxz
  · simpa only [smul_add] using hscale (y + z) hyz
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
