-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.higher_node_entry_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:22:09.628398+00:00
-- url     : https://prove2.me/submissions/06fe564a-eb84-484b-a8c4-f1fa09dd0e78

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_88.hex_b6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponseSupport
import Definitions.hex_b7.hex_d7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeSoundness
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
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
import Theorems.hex_ae.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_eq_true
import Theorems.hex_c5.hex_18.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rootFence_nonnegative_rat_sound
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval Checks.RationalPower
/-- Every accepted original node comparison has the required real support bound. -/
theorem _root_.solution (entry : Entry) (P : Parameters)
    (hget : parameters[entry.row]? = some P)
    (hP : 1 < P.U ∧ 0 < P.h * P.U ∧ 0 ≤ P.k ∧ P.v ≤ P.k ∧ P.k ≤ 1)
    (hcheck : checkEntry entry = true) :
    positiveColumnSupport (P.U : ℝ) (entry.x : ℝ)
      (((P.k - entry.i) * (1 - entry.x) : ℚ) : ℝ) ≤ (higherNodeRight P entry : ℝ) := by
  let H := (P.k - entry.i) * (1 - entry.x)
  let R := higherNodeRight P entry
  let W := entry.Hpow.lo * (1 - entry.Xpow.hi)
  let we := 1 / (P.U + 1)
  let re := P.U / (P.U + 1)
  have hraw :
      (((decide (0 ≤ entry.i ∧ entry.i ≤ P.v ∧ 0 ≤ entry.x ∧ entry.x ≤ 1 ∧
        0 ≤ entry.width ∧ 0 ≤ R ∧ 0 ≤ W) &&
        rootFence (RatBounds.point H) P.U.num.natAbs P.U.den entry.Hpow.lo entry.Hpow.hi) &&
      (rootFence (RatBounds.point entry.x) P.U.num.natAbs P.U.den entry.Xpow.lo entry.Xpow.hi &&
        rootFence (RatBounds.point W) we.num.natAbs we.den entry.Wpow.lo entry.Wpow.hi)) &&
      (if 1 < R then true else
        rootFence (RatBounds.point R) re.num.natAbs re.den entry.Rpow.lo entry.Rpow.hi &&
        decide (1 < entry.Wpow.lo + entry.Rpow.lo))) = true := by
    simpa only [checkEntry, hget, H, R, W, we, re, higherNodeRight] using hcheck
  rcases Bool.and_eq_true_iff.mp hraw with ⟨hfirst, hlast⟩
  rcases Bool.and_eq_true_iff.mp hfirst with ⟨hguardH, hXW⟩
  rcases Bool.and_eq_true_iff.mp hguardH with ⟨hguard, hHf⟩
  rcases Bool.and_eq_true_iff.mp hXW with ⟨hXf, hWf⟩
  have hguards := of_decide_eq_true hguard
  rcases hguards with ⟨hi0, hiv, hx0, hx1, _hwidth, hR0, hW0⟩
  have hu0 : 0 < P.U := zero_lt_one.trans hP.1
  have hur : 0 < P.U + 1 := by linarith only [hu0]
  have hwe : 0 ≤ we := (one_div_pos.mpr hur).le
  have hre : 0 ≤ re := (div_pos hu0 hur).le
  have hU : (1 : ℝ) < P.U := by exact_mod_cast hP.1
  have hu : (0 : ℝ) < P.U := by exact_mod_cast hu0
  have hR : (0 : ℝ) ≤ R := by exact_mod_cast hR0
  have hHdom : (H : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have hHi : entry.i ≤ P.k := hiv.trans hP.2.2.2.1
    have hh : H ≤ P.k - entry.i := by
      have hh' := mul_le_mul_of_nonneg_left (by linarith only [hx0] : 1 - entry.x ≤ 1)
        (sub_nonneg.mpr hHi)
      simpa only [mul_one] using hh'
    constructor
    · exact_mod_cast mul_nonneg (sub_nonneg.mpr hHi) (sub_nonneg.mpr hx1)
    · exact_mod_cast (show H ≤ 1 by linarith only [hh, hi0, hP.2.2.2.2])
  have hxp := rootFence_nonnegative_rat_sound hu0.le hXf
    (show Contains (RatBounds.point entry.x) (entry.x : ℝ) from ⟨le_rfl, le_rfl⟩)
  have hhp := rootFence_nonnegative_rat_sound hu0.le hHf
    (show Contains (RatBounds.point H) (H : ℝ) from ⟨le_rfl, le_rfl⟩)
  have hwp := rootFence_nonnegative_rat_sound hwe hWf
    (show Contains (RatBounds.point W) (W : ℝ) from ⟨le_rfl, le_rfl⟩)
  have hx : (entry.x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hx0, by exact_mod_cast hx1⟩
  have hxl0 : (0 : ℝ) ≤ entry.Hpow.lo := by
    exact_mod_cast ((rootFence_eq_true _ _ _ _ _).mp hHf).2.2.2.1
  have hactual0 : 0 ≤ (H : ℝ) ^ (P.U : ℝ) * (1 - (entry.x : ℝ) ^ (P.U : ℝ)) := by
    have hxpow : (entry.x : ℝ) ^ (P.U : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu.le
    exact mul_nonneg (Real.rpow_nonneg hHdom.1 _) (sub_nonneg.mpr hxpow)
  have hactual1 : (H : ℝ) ^ (P.U : ℝ) * (1 - (entry.x : ℝ) ^ (P.U : ℝ)) ≤ 1 := by
    have hxpow : (entry.x : ℝ) ^ (P.U : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu.le
    have hHpow : (H : ℝ) ^ (P.U : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hHdom.1 hHdom.2 hu.le
    have hh := mul_le_mul_of_nonneg_right hHpow (sub_nonneg.mpr hxpow)
    nlinarith only [hh, Real.rpow_nonneg hx.1 (P.U : ℝ)]
  let core := ((H : ℝ) ^ (P.U : ℝ) * (1 - (entry.x : ℝ) ^ (P.U : ℝ))) ^
    (1 / ((P.U : ℝ) + 1))
  have hcore0 : 0 ≤ core := Real.rpow_nonneg hactual0 _
  have hcore1 : core ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hactual0 hactual1
      (one_div_pos.mpr (by linarith only [hu] : 0 < (P.U : ℝ) + 1)).le
  have hsupport1 : positiveColumnSupport (P.U : ℝ) entry.x H ≤ 1 := by
    exact (Real.rpow_le_rpow (sub_nonneg.mpr hcore1) (sub_le_self 1 hcore0)
      (by linarith only [(one_div_pos.mpr hu)] : 0 ≤ 1 + 1 / (P.U : ℝ))).trans_eq (Real.one_rpow _)
  change positiveColumnSupport (P.U : ℝ) entry.x H ≤ (R : ℝ)
  by_cases hbig : 1 < R
  · exact hsupport1.trans (by exact_mod_cast hbig.le)
  · rw [if_neg hbig] at hlast
    rcases Bool.and_eq_true_iff.mp hlast with ⟨hRf, hmargin⟩
    have hm : (1 : ℝ) < (entry.Wpow.lo : ℝ) + (entry.Rpow.lo : ℝ) := by
      exact_mod_cast of_decide_eq_true hmargin
    have hrp := rootFence_nonnegative_rat_sound hre hRf
      (show Contains (RatBounds.point R) (R : ℝ) from ⟨le_rfl, le_rfl⟩)
    have hWlower : (W : ℝ) ≤ (H : ℝ) ^ (P.U : ℝ) * (1 - (entry.x : ℝ) ^ (P.U : ℝ)) := by
      have hxpow : (entry.x : ℝ) ^ (P.U : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hu.le
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [hxp.2] :
        1 - (entry.Xpow.hi : ℝ) ≤ 1 - (entry.x : ℝ) ^ (P.U : ℝ)) hxl0
      have h2 := mul_le_mul_of_nonneg_right hhp.1 (sub_nonneg.mpr hxpow)
      dsimp only [W]
      push_cast
      exact h1.trans h2
    have hwcast : (we : ℝ) = 1 / ((P.U : ℝ) + 1) := by dsimp only [we]; push_cast; rfl
    have hrcast : (re : ℝ) = (P.U : ℝ) / ((P.U : ℝ) + 1) := by dsimp only [re]; push_cast; rfl
    have hcorebound : (entry.Wpow.lo : ℝ) ≤ core := by
      have hh := Real.rpow_le_rpow (by exact_mod_cast hW0 : (0 : ℝ) ≤ W) hWlower
        (one_div_pos.mpr (by linarith only [hu] : 0 < (P.U : ℝ) + 1)).le
      rw [hwcast] at hwp
      exact hwp.1.trans hh
    rw [hrcast] at hrp
    have hcomp : 1 - core ≤ (R : ℝ) ^ ((P.U : ℝ) / ((P.U : ℝ) + 1)) := by
      linarith only [hm, hcorebound, hrp.1]
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr hcore1) hcomp
      (by linarith only [(one_div_pos.mpr hu)] : 0 ≤ 1 + 1 / (P.U : ℝ))
    rw [← Real.rpow_mul hR] at hh
    have he : ((P.U : ℝ) / ((P.U : ℝ) + 1)) * (1 + 1 / (P.U : ℝ)) = 1 := by
      field_simp [hu.ne', (show (P.U : ℝ) + 1 ≠ 0 by linarith only [hu])]
    rw [he, Real.rpow_one] at hh
    exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
