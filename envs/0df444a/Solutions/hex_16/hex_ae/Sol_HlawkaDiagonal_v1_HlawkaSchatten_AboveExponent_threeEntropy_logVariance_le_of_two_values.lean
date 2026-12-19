-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.threeEntropy_logVariance_le_of_two_values
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:54.934257+00:00
-- url     : https://prove2.me/submissions/bfe95b71-7c76-4aca-a96c-b9e82c346e12

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_75.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threePoint_binaryLogVariance_bound
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private noncomputable def varianceThree (a b c : ℝ) : ℝ :=
  let H := Real.negMulLog a + Real.negMulLog b + Real.negMulLog c
  a * (Real.log a + H) ^ 2 + b * (Real.log b + H) ^ 2 + c * (Real.log c + H) ^ 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem twoGroup_ratio {a b w z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) (hz : 0 < z) (hs : w + z = 1) (haw : a ≤ w) (hzb : z ≤ 2 * b) :
    a / b ≤ 2 * (1 + |w - z|) / (1 - |w - z|) := by
  let t := |w - z|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t < 1 := abs_lt.mpr ⟨by linarith only [hw, hs], by linarith only [hz, hs]⟩
  have hab : a / b ≤ 2 * w / z := by
    apply (div_le_div_iff₀ hb hz).mpr
    have h := mul_le_mul haw hzb hz.le hw.le
    nlinarith only [h]
  have hwz : w / z ≤ (1 + t) / (1 - t) := by
    apply (div_le_div_iff₀ hz (sub_pos.mpr ht1)).mpr
    have hwt : w - z ≤ t := le_abs_self _
    have hsum := congrArg (fun u : ℝ => u * t) hs
    nlinarith only [hwt, hsum]
  have htwice := mul_le_mul_of_nonneg_left hwz (by norm_num : (0 : ℝ) ≤ 2)
  apply hab.trans
  convert! htwice using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem twoGroup_variance {a b w z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) (hz : 0 < z) (hs : w + z = 1)
    (haw : a ≤ w) (hwa : w ≤ 2 * a) (hbz : b ≤ z) (hzb : z ≤ 2 * b) :
    w * (Real.log a - (w * Real.log a + z * Real.log b)) ^ 2 +
      z * (Real.log b - (w * Real.log a + z * Real.log b)) ^ 2 ≤ (4 / 5 : ℝ) := by
  let t := |w - z|
  let R := 2 * (1 + t) / (1 - t)
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t < 1 := abs_lt.mpr ⟨by linarith only [hw, hs], by linarith only [hz, hs]⟩
  have hR : 1 < R := by
    apply (lt_div_iff₀ (sub_pos.mpr ht1)).mpr
    linarith only [ht0]
  have hR0 : 0 ≤ Real.log R := (Real.log_pos hR).le
  have hab : a / b ≤ R := twoGroup_ratio ha hb hw hz hs haw hzb
  have hba : b / a ≤ R := by
    simpa only [abs_sub_comm, t, R] using
      twoGroup_ratio hb ha hz hw (by linarith only [hs]) hbz hwa
  have hlogab := Real.log_le_log (div_pos ha hb) hab
  have hlogba := Real.log_le_log (div_pos hb ha) hba
  rw [Real.log_div ha.ne' hb.ne'] at hlogab
  rw [Real.log_div hb.ne' ha.ne'] at hlogba
  have hlog : |Real.log a - Real.log b| ≤ Real.log R :=
    abs_le.mpr ⟨by linarith only [hlogba], hlogab⟩
  have hsq : (Real.log a - Real.log b) ^ 2 ≤ (Real.log R) ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hlog)
      (add_nonneg hR0 (abs_nonneg (Real.log a - Real.log b)))
    nlinarith only [hm, sq_abs (Real.log a - Real.log b)]
  have hprod : w * z = (1 - t ^ 2) / 4 := by
    dsimp only [t]
    rw [sq_abs]
    have hsqsum : (w + z) ^ 2 = 1 := by rw [hs]; norm_num
    nlinarith only [hsqsum]
  calc
    _ = w * z * (Real.log a - Real.log b) ^ 2 := by
      have he : z = 1 - w := by linarith only [hs]
      rw [he]
      ring
    _ ≤ w * z * Real.log R ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hw.le hz.le)
    _ = (1 - t ^ 2) * Real.log R ^ 2 / 4 := by rw [hprod]; ring
    _ ≤ (4 / 5 : ℝ) := threePoint_binaryLogVariance_bound ⟨ht0, ht1.le⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem varianceThree_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    varianceThree 0 a b ≤ (4 / 5 : ℝ) := by
  rcases eq_or_lt_of_le ha with ha | ha
  · rw [← ha] at hs ⊢
    have hb1 : b = 1 := by linarith only [hs]
    norm_num [hb1, varianceThree, Real.negMulLog]
  rcases eq_or_lt_of_le hb with hb | hb
  · rw [← hb] at hs ⊢
    have ha1 : a = 1 := by linarith only [hs]
    norm_num [ha1, varianceThree, Real.negMulLog]
  have h := twoGroup_variance ha hb ha hb hs le_rfl (by linarith only [ha])
    le_rfl (by linarith only [hb])
  convert! h using 1 <;> dsimp [varianceThree, Real.negMulLog] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem varianceThree_duplicate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 2 * a + b = 1) : varianceThree a a b ≤ (4 / 5 : ℝ) := by
  rcases eq_or_lt_of_le ha with ha | ha
  · rw [← ha] at hs ⊢
    have hb1 : b = 1 := by linarith only [hs]
    norm_num [hb1, varianceThree, Real.negMulLog]
  rcases eq_or_lt_of_le hb with hb | hb
  · rw [← hb] at hs ⊢
    have ha1 : a = 1 / 2 := by linarith only [hs]
    norm_num [ha1, varianceThree, Real.negMulLog] <;> ring <;> norm_num
  have h := twoGroup_variance ha hb (show 0 < 2 * a by positivity) hb hs
    (by linarith only [ha]) le_rfl le_rfl (by linarith only [hb])
  convert! h using 1 <;> dsimp [varianceThree, Real.negMulLog] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Actual probability vectors with at most two positive atom sizes satisfy the variance bound. -/
theorem _root_.solution (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (htwo : ∃ a b : ℝ, ∀ i, r i = 0 ∨ r i = a ∨ r i = b) :
    ∑ i, r i * (Real.log (r i) + threeEntropy r) ^ 2 ≤ (4 / 5 : ℝ) := by
  have hsum : r 0 + r 1 + r 2 = 1 := by simpa only [Fin.sum_univ_three] using hs
  have hvar : (∑ i, r i * (Real.log (r i) + threeEntropy r) ^ 2) =
      varianceThree (r 0) (r 1) (r 2) := by simp only [Fin.sum_univ_three, threeEntropy, varianceThree]
  rw [hvar]
  by_cases h0 : r 0 = 0
  · rw [h0]
    exact varianceThree_zero (hr 1) (hr 2) (by linarith only [hsum, h0])
  by_cases h1 : r 1 = 0
  · rw [h1]
    have h := varianceThree_zero (hr 0) (hr 2) (by linarith only [hsum, h1])
    convert! h using 1 <;> dsimp only [varianceThree] <;> ring
  by_cases h2 : r 2 = 0
  · rw [h2]
    have h := varianceThree_zero (hr 0) (hr 1) (by linarith only [hsum, h2])
    convert! h using 1 <;> dsimp only [varianceThree] <;> ring
  rcases htwo with ⟨a, b, h⟩
  have hchoice (i : Fin 3) : r i = a ∨ r i = b := by
    apply (h i).resolve_left
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have heq : r 0 = r 1 ∨ r 0 = r 2 ∨ r 1 = r 2 := by
    rcases hchoice 0 with h00 | h00 <;> rcases hchoice 1 with h11 | h11 <;>
      rcases hchoice 2 with h22 | h22 <;> simp_all
  rcases heq with h01 | h02 | h12
  · rw [← h01]
    exact varianceThree_duplicate (hr 0) (hr 2) (by linarith only [hsum, h01])
  · rw [← h02]
    have h := varianceThree_duplicate (hr 0) (hr 1) (by linarith only [hsum, h02])
    convert! h using 1 <;> dsimp only [varianceThree] <;> ring
  · rw [← h12]
    have h := varianceThree_duplicate (hr 1) (hr 0) (by linarith only [hsum, h12])
    convert! h using 1 <;> dsimp only [varianceThree] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
