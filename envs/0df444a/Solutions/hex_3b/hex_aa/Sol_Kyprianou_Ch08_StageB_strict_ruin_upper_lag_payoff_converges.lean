-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_converges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:46:41.605635+00:00
-- url     : https://prove2.me/submissions/e69ef462-8b3c-4908-8b33-2f949748ec98

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_10.hex_09.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_tendsto_of_uniform_lag
import Theorems.hex_0e.hex_78.Thm_Kyprianou_Ch08_StageB_discountedExpSample_tendsto_of_rightClock
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ) (e : ℕ → ℝ)
    (q θ a : ℝ) (he : Tendsto e atTop (𝓝 0))
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + e n)
    (hrc : ∀ t, ContinuousWithinAt U (Ici t) t) :
    let τ : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => U t) 0 ()
    let σ : ℕ → ℝ≥0∞ := fun n => tauMinus (fun t (_ : Unit) => V n t) 0 ()
    let payoff := fun (f : ℝ≥0 → ℝ) (s : ℝ≥0∞) => if s = ⊤ then 0 else
      Real.exp (-q * (s.toNNReal : ℝ) - θ * (a - f s.toNNReal))
    Tendsto (fun n => payoff (V n) (σ n)) atTop (𝓝 (payoff U τ)) := by
  intro τ σ payoff
  obtain ⟨hcl, hlim⟩ := strict_ruin_clock_tendsto_of_uniform_lag U V e he hL hU
  change (∀ n, τ ≤ σ n) at hcl
  change Tendsto σ atTop (nhds (X := ℝ≥0∞) τ) at hlim
  by_cases ht : τ = ⊤
  · have hσ (n : ℕ) : σ n = ⊤ := top_le_iff.mp (ht ▸ hcl n)
    simpa only [payoff, hσ, ht, if_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have htval : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal ht
  have hfin : ∀ᶠ n in atTop, σ n ≠ ⊤ := by
    exact ((tendsto_order.mp hlim).2 ⊤ (lt_top_iff_ne_top.mpr ht)).mono (fun _ h => h.ne)
  have hdev : Tendsto (fun n => V n (σ n).toNNReal - U (σ n).toNNReal) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hL n _))
      (fun n => (sub_le_iff_le_add).mpr (by simpa only [add_comm] using hU n (σ n).toNNReal)) he
  have hdexp : Tendsto (fun n => Real.exp (θ * (V n (σ n).toNNReal - U (σ n).toNNReal)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (hdev.const_mul θ)
  have hPay := discountedExpSample_tendsto_of_rightClock atTop σ
    (fun t => a - U t) τ.toNNReal q θ (continuousWithinAt_const.sub (hrc _))
    (by rwa [htval]) (by simpa only [htval] using Filter.Eventually.of_forall hcl)
  change Tendsto (fun n => payoff U (σ n)) atTop
      (𝓝 (Real.exp (-q * (τ.toNNReal : ℝ) - θ * (a - U τ.toNNReal)))) at hPay
  rw [show payoff U τ = _ from if_neg ht]
  have hh := hPay.mul hdexp
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hfin] with n hn
  simp only [payoff, hn, if_false, ← Real.exp_add]
  congr 1
  ring
