-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.normSlope_eq_unitGradient
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:32:38.267645+00:00
-- url     : https://prove2.me/submissions/622930cf-854b-45c1-a73b-a440aa8e5778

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
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
open HlawkaDiagonal_v1.HlawkaSchatten HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
/-- A norm derivative pairs with the power gradient of the actual unit vector. -/

theorem solution {p : ℝ} (hp : 2 < p) (v h : ι → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) :
    _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h = ∑ m, _root_.HlawkaSchatten.powerGradient p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) * h m := by
  have hp0 : 0 < p := by linarith
  have hn : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1) := Real.rpow_pos_of_pos hv _
  have hg (m : ι) : _root_.HlawkaSchatten.powerGradient p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) =
      (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p (v m) := by
    have hs := powerGradient_mul_of_pos p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) hv
    rw [mul_div_cancel₀ _ hv.ne'] at hs
    calc
      _root_.HlawkaSchatten.powerGradient p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) =
          ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1)) *
            _root_.HlawkaSchatten.powerGradient p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) := by rw [inv_mul_cancel₀ hn.ne', one_mul]
      _ = (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))⁻¹ *
          (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1) * _root_.HlawkaSchatten.powerGradient p (v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v)) := by ring
      _ = (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p (v m) := by rw [← hs]
  unfold _root_.HlawkaSchatten.DiagonalConstruction.normSlope
  rw [powerSum_root_pred hp0]
  unfold _root_.HlawkaSchatten.DiagonalConstruction.powerPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hg]
  unfold _root_.HlawkaSchatten.powerGradient
  ring
