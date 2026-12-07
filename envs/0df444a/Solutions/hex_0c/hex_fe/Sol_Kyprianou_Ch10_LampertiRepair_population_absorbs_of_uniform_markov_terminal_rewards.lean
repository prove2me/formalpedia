-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_absorbs_of_uniform_markov_terminal_rewards
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:48:22.031501+00:00
-- url     : https://prove2.me/submissions/3542e20e-b5a4-433c-bb72-573f1abb1eba

import Theorems.hex_63.hex_75.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_absorption_of_rational_small_value_bounds
import Theorems.hex_ba.hex_05.Thm_Kyprianou_Ch10_LampertiRepair_population_small_before_terminal_reward_bound
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y) (x : Time)
    (f g : Mass → Mass) (hf : Measurable f) (hg : Continuous g)
    (hFg : ∀ a, 0 < g a → 0 < f a)
    (ε K : ℚ → ℕ → Mass) (hE : ∀ q n, 0 < ε q n) (hLim : ∀ q, Tendsto (K q) atTop (𝓝 0))
    (hBound : ∀ (q : ℚ) n (s : Time), s < Real.toNNReal (q : ℝ) → ∀ a, g a < ε q n →
      (∫⁻ z, f z ∂extendedTransition Y (Real.toNNReal (q : ℝ)-s) a) ≤ K q n) :
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → g (Y.process s w) = 0 → g (Y.process t w) = 0 := by
  refine Kyprianou.Ch10.LampertiRepair.right_continuous_absorption_of_rational_small_value_bounds (Y.law x)
    (fun s w => g (Y.process s w)) (fun s => hg.measurable.comp (Y.measurable_coordinate s))
    ?_ ε hE K hLim (fun q w => f (Y.process (Real.toNNReal (q : ℝ)) w))
    (fun _ => hf.comp (Y.measurable_coordinate _)) (fun _ _ h => hFg _ h) ?_
  · filter_upwards [hC.1 x] with w hw
    exact fun s => hg.continuousAt.tendsto.comp (hw s)
  · intro q n
    exact Kyprianou.Ch10.LampertiRepair.population_small_before_terminal_reward_bound Y hY hM x (Real.toNNReal (q : ℝ))
      f g hf hg.measurable (ε q n) (K q n) (hBound q n)
