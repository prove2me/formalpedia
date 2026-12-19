-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.real_bound_of_fin_three
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:20.452705+00:00
-- url     : https://prove2.me/submissions/cfdab1d6-b405-4ab0-aa38-f87eb91ee1a9

import Definitions.hex_3b.hex_07.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_Sparsification
import Definitions.hex_8b.hex_a1.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_WeightedCoordinates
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
import Theorems.hex_51.hex_3e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_concaveOn_weightedNorm
import Theorems.hex_fe.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_continuous_weightedNorm
import Theorems.hex_1b.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_exists_sparse_concave_minimizer
import Theorems.hex_b4.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasHlawkaConstant_of_card_le_three
import Theorems.hex_bb.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_reweight
import Theorems.hex_38.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_subtype
import Theorems.hex_81.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_reweight_add
import Theorems.hex_4f.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_weightedNorm_one
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem pair_power_sum_pos {p a b c : ℝ} (hp : 0 < p)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < |a + b| ^ p + |a + c| ^ p + |b + c| ^ p := by
  have h1 := Real.rpow_nonneg (abs_nonneg (a + b)) p
  have h2 := Real.rpow_nonneg (abs_nonneg (a + c)) p
  have h3 := Real.rpow_nonneg (abs_nonneg (b + c)) p
  by_contra hn
  have hn' : |a + b| ^ p + |a + c| ^ p + |b + c| ^ p ≤ 0 := le_of_not_gt hn
  have hab : a + b = 0 := abs_eq_zero.mp
    ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp (by linarith : |a + b| ^ p = 0))
  have hac : a + c = 0 := abs_eq_zero.mp
    ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp (by linarith : |a + c| ^ p = 0))
  have hbc : b + c = 0 := abs_eq_zero.mp
    ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp (by linarith : |b + c| ^ p = 0))
  rcases h with h | h | h <;> apply h <;> linarith
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem bound_of_fin_three_active {p K : ℝ} (hp : 1 < p) (hK : 1 / 2 ≤ K)
    (h3 : _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin 3 → ℝ) → ℝ) K)
    (x y z : ι → ℝ) (hrow : ∀ i, x i ≠ 0 ∨ y i ≠ 0 ∨ z i ≠ 0) :
    _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤ K * _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  let A : ι → Fin 3 → ℝ := fun i ↦ ![|x i + y i| ^ p, |x i + z i| ^ p, |y i + z i| ^ p]
  let b : Fin 3 → ℝ := fun k ↦ ∑ i, A i k
  let F : (ι → ℝ) → ℝ := fun w ↦
    (2 * K - 1) * (weightedNorm p x w + weightedNorm p y w + weightedNorm p z w) +
      weightedNorm p (x + y + z) w
  have hA : ∀ i k, 0 ≤ A i k := by
    intro i k
    fin_cases k <;> exact Real.rpow_nonneg (abs_nonneg _) p
  have hpos : ∀ i, 0 < ∑ k, A i k := by
    intro i
    simpa only [A, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      pair_power_sum_pos hp0 (hrow i)
  have hF : Continuous F :=
    (continuous_const.mul (((continuous_weightedNorm hp0 x).add
      (continuous_weightedNorm hp0 y)).add (continuous_weightedNorm hp0 z))).add
        (continuous_weightedNorm hp0 (x + y + z))
  have hconc : ConcaveOn ℝ {w : ι → ℝ | ∀ i, 0 ≤ w i} F := by
    exact (ConcaveOn.smul (by linarith : 0 ≤ 2 * K - 1)
      (((concaveOn_weightedNorm hp x).add (concaveOn_weightedNorm hp y)).add
        (concaveOn_weightedNorm hp z))).add (concaveOn_weightedNorm hp (x + y + z))
  have hseed : (fun _ : ι ↦ (1 : ℝ)) ∈ momentFiber A b := by
    exact ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp [b]⟩
  obtain ⟨w, hw, hmin, hcard⟩ := exists_sparse_concave_minimizer A b hA hpos F hF hconc _ hseed
  let J := {i : ι // w i ≠ 0}
  let R : (ι → ℝ) → J → ℝ := fun v j ↦ reweight p w v j.val
  have hadd (u v : ι → ℝ) : R (u + v) = R u + R v := by
    ext j
    exact congrFun (reweight_add p w u v) j.val
  have hnorm (v : ι → ℝ) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (R v) = weightedNorm p v w := by
    change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (fun j : J ↦ reweight p w v j.val) = _
    rw [lpNorm_subtype hp0 (reweight p w v) (fun i ↦ w i ≠ 0)]
    · exact lpNorm_reweight hp0 w v hw.1
    · intro i hi
      simp [reweight, not_ne_iff.mp hi, hp0.ne']
  have hxy : weightedNorm p (x + y) w = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y) := by
    unfold weightedNorm _root_.HlawkaSchatten.DiagonalConstruction.lpNorm
    congr 1
    simpa only [A, b, Pi.add_apply, Real.norm_eq_abs, Matrix.cons_val_zero] using hw.2 0
  have hxz : weightedNorm p (x + z) w = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + z) := by
    unfold weightedNorm _root_.HlawkaSchatten.DiagonalConstruction.lpNorm
    congr 1
    simpa only [A, b, Pi.add_apply, Real.norm_eq_abs, Matrix.cons_val_one,
      Matrix.cons_val_zero] using hw.2 1
  have hyz : weightedNorm p (y + z) w = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (y + z) := by
    unfold weightedNorm _root_.HlawkaSchatten.DiagonalConstruction.lpNorm
    congr 1
    simpa only [A, b, Pi.add_apply, Real.norm_eq_abs, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using hw.2 2
  have h := (hasHlawkaConstant_of_card_le_three hp0 hcard h3) (R x) (R y) (R z)
  simp only [_root_.HlawkaSchatten.tripleGap, _root_.HlawkaSchatten.pairGapSum, _root_.HlawkaSchatten.pairGap, ← hadd, hnorm, hxy, hxz, hyz] at h
  dsimp only [F] at hmin
  simp only [weightedNorm_one] at hmin
  dsimp only [_root_.HlawkaSchatten.tripleGap, _root_.HlawkaSchatten.pairGapSum, _root_.HlawkaSchatten.pairGap]
  nlinarith
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- A real coordinate inequality in dimension three implies the same bound
in every finite coordinate dimension, for constants at least one half. -/
theorem _root_.solution {p K : ℝ} (hp : 1 < p) (hK : 1 / 2 ≤ K)
    (h3 : _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin 3 → ℝ) → ℝ) K) :
    _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (ι → ℝ) → ℝ) K := by
  classical
  intro x y z
  have hp0 : 0 < p := zero_lt_one.trans hp
  let P := fun i ↦ x i ≠ 0 ∨ y i ≠ 0 ∨ z i ≠ 0
  let J := {i : ι // P i}
  let R : (ι → ℝ) → J → ℝ := fun v j ↦ v j.val
  have hadd (u v : ι → ℝ) : R (u + v) = R u + R v := rfl
  have hnorm (v : ι → ℝ) (hv : ∀ i, x i = 0 → y i = 0 → z i = 0 → v i = 0) :
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (R v) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
    apply lpNorm_subtype hp0 v P
    intro i hi
    have hzero : x i = 0 ∧ y i = 0 ∧ z i = 0 := by simpa [P] using hi
    exact hv i hzero.1 hzero.2.1 hzero.2.2
  have h := bound_of_fin_three_active hp hK h3 (R x) (R y) (R z) (fun j ↦ j.property)
  simp only [_root_.HlawkaSchatten.tripleGap, _root_.HlawkaSchatten.pairGapSum, _root_.HlawkaSchatten.pairGap, ← hadd] at h
  rw [hnorm x (by intros; assumption), hnorm y (by intros; assumption),
    hnorm z (by intros; assumption),
    hnorm (x + y + z) (by intros; simp_all),
    hnorm (x + y) (by intros; simp_all),
    hnorm (x + z) (by intros; simp_all),
    hnorm (y + z) (by intros; simp_all)] at h
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
