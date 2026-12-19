-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.hasDerivAt_cyclicCostPerInput
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:54:15.176569+00:00
-- url     : https://prove2.me/submissions/2b805631-d4da-467d-964a-5499c0275d26

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem gradient_positive {p t : ℝ} (ht : 0 < t) :
    _root_.HlawkaSchatten.powerGradient p t = t ^ (p - 1) := by
  unfold _root_.HlawkaSchatten.powerGradient
  rw [abs_of_pos ht, ← Real.rpow_add_one ht.ne']
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem root_power_inv {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (k : ℝ) :
    u ^ (1 / p - k) = 1 / (u ^ (1 / p)) ^ (k * p - 1) := by
  conv_rhs => rw [one_div]
  rw [← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
  congr 1
  field_simp [hp.ne']
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem a_slope_eq {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    z ^ (p - 1) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p z ^ (p - 1) =
      1 * _root_.HlawkaSchatten.powerGradient p z * (2 + 1 * |z| ^ p) ^ (1 / p - 1) := by
  rw [root_power_inv (by positivity) hp 1, gradient_positive hz]
  simp only [one_mul, abs_of_pos hz, div_eq_mul_inv]
  congr 1
  simp [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA, add_comm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem weighted_root_deriv {p : ℝ} (hp : 2 < p)
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (c + b * |z| ^ p) ^ (1 / p))
      (b * _root_.HlawkaSchatten.powerGradient p t * (c + b * |t| ^ p) ^ (1 / p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hbase : 0 < c + b * |t| ^ p := add_pos_of_pos_of_nonneg hc
    (mul_nonneg hb (Real.rpow_nonneg (abs_nonneg t) p))
  have h := (((hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_mul b).const_add c).rpow_const (p := 1 / p) (Or.inl hbase.ne')
  convert! h using 1
  unfold _root_.HlawkaSchatten.powerGradient
  field_simp [hp0.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem a_deriv {p : ℝ} (hp : 2 < p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (_root_.HlawkaSchatten.DiagonalConstruction.cyclicA p) (t ^ (p - 1) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p t ^ (p - 1)) t := by
  have hd := weighted_root_deriv hp (c := 2) (b := 1) (by norm_num) (by norm_num) t
  have he : _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p =ᶠ[𝓝 t] (fun z : ℝ => (2 + 1 * |z| ^ p) ^ (1 / p)) := by
    filter_upwards [eventually_gt_nhds ht] with z hz
    simp [_root_.HlawkaSchatten.DiagonalConstruction.cyclicA, abs_of_pos hz, add_comm]
  rw [← a_slope_eq (by linarith) ht] at hd
  exact hd.congr_of_eventuallyEq he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem b_slope_eq {p : ℝ} (hp : 0 < p) (z : ℝ) :
    2 * _root_.HlawkaSchatten.powerGradient p (1 - z) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p z ^ (p - 1) =
      2 * _root_.HlawkaSchatten.powerGradient p (1 - z) *
        ((2 : ℝ) ^ p + 2 * |1 - z| ^ p) ^ (1 / p - 1) := by
  rw [root_power_inv (by positivity) hp 1]
  simp only [one_mul, div_eq_mul_inv]
  congr 1
  simp [_root_.HlawkaSchatten.DiagonalConstruction.cyclicB, add_comm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem b_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (_root_.HlawkaSchatten.DiagonalConstruction.cyclicB p)
      (-(2 * _root_.HlawkaSchatten.powerGradient p (1 - t) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p t ^ (p - 1))) t := by
  have hd := (weighted_root_deriv hp (c := (2 : ℝ) ^ p) (b := 2)
    (by positivity) (by norm_num) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  convert! hd using 1
  · funext z
    simp only [Function.comp_def, _root_.HlawkaSchatten.DiagonalConstruction.cyclicB]
    congr 1
    ring
  · rw [b_slope_eq (by linarith)]
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
theorem solution {p : ℝ} (hp : 2 < p) (ell : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cyclicCostPerInput p ell) (cyclicCostSlope p ell t) t := by
  have hl := (((hasDerivAt_id t).const_sub 2).const_mul (ell * (3 : ℝ) ^ (1 / p))).div_const 3
  have hd := (((a_deriv hp ht).const_mul (2 - ell)).add hl).sub (b_deriv hp t)
  convert! hd using 1
  unfold cyclicCostSlope
  ring
