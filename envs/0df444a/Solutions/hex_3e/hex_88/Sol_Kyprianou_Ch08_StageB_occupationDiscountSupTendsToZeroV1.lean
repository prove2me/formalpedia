-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.occupationDiscountSupTendsToZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:43.051089+00:00
-- url     : https://prove2.me/submissions/0e50cf3c-756c-4ef9-ac9f-bb1ea1c4b515

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

theorem solution {T : Type} [MeasurableSpace T] (μ : Measure T)
    (t : T → ℝ) (ht : Measurable t) (ht0 : ∀ u, 0 ≤ t u)
    (f : T → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u ∂μ) = ⨆ n : ℕ, ∫⁻ u, ENNReal.ofReal
      (Real.exp (-(1 / (((n+1 : ℕ) : ℝ))) * t u)) * f u ∂μ := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let w (n : ℕ) (u : T) := ENNReal.ofReal (Real.exp (-d n * t u))
  have hM (n : ℕ) : Measurable (fun u => w n u * f u) :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul ht)).ennreal_ofReal).mul hf)
  have hdM : Antitone d := by
    intro i j hij
    change 1 / ((j : ℝ)+1) ≤ 1 / ((i : ℝ)+1)
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hwM (u : T) : Monotone (fun n => w n u) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hdM hij)) (ht0 u)))
  have hMon : Monotone (fun n u => w n u * f u) :=
    fun i j hij u => by
      apply mul_le_mul' (hwM u hij) le_rfl
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp (u : T) : (⨆ n : ℕ, (w n u)) = 1 := by
    have hlim : Tendsto (fun n => w n u) atTop (𝓝 1) := by
      have hh : Tendsto (fun n => -d n * t u) atTop (𝓝 (0 : ℝ)) := by
        simpa using hd.neg.mul_const (t u)
      have he := (ENNReal.continuous_ofReal.tendsto (Real.exp 0)).comp
        ((Real.continuous_exp.tendsto 0).comp hh)
      simpa [w, Function.comp_def] using he
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hwM u)) hlim
  have hEq : (fun u => ⨆ n : ℕ, w n u * f u) = f := by
    funext u
    rw [← ENNReal.iSup_mul, hp u, one_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  change (∫⁻ u, f u ∂μ) = ⨆ n, ∫⁻ u, w n u * f u ∂μ
  rw [← lintegral_iSup hM hMon, hEq]
