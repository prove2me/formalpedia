-- Prove2me | solution 1 for GlobalTheory.measurable_iteratedDeriv_of_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:31.6043+00:00
-- url     : https://prove2.me/submissions/3cbc502b-9b9f-46cb-873f-ef4608eb3f99

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Type} [MeasurableSpace X]
    (F : ℂ → X → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hdiff : ∀ g, DifferentiableOn ℂ (F · g) V) (hmeas : ∀ s ∈ V, Measurable (F s)) (n : ℕ) :
    (∀ g, DifferentiableOn ℂ (iteratedDeriv n (F · g)) V) ∧
      ∀ s ∈ V, Measurable (fun g => iteratedDeriv n (F · g) s) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using ⟨hdiff, hmeas⟩
  | succ n ih =>
    obtain ⟨ihd, ihm⟩ := ih
    refine ⟨fun g => ?_, fun s hs => ?_⟩
    · rw [iteratedDeriv_succ]
      exact (ihd g).deriv hV
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV s hs
      set t : ℕ → ℂ := fun m => s + (((ε / 2) * (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) with ht
      have hpos : ∀ m : ℕ, 0 < (ε / 2) * (1 / ((m : ℝ) + 1)) := fun m => by positivity
      have htV : ∀ m, t m ∈ V := fun m => by
        apply hball
        rw [Metric.mem_ball, ht, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hpos m)]
        have : 1 / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        nlinarith
      have htne : ∀ m, t m ≠ s := fun m => by
        intro h
        have h2 : (((ε / 2) * (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
          have := congrArg (· - s) h; simpa [ht] using this
        exact (hpos m).ne' (by exact_mod_cast h2)
      have hlim : Tendsto t atTop (𝓝[≠] s) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall htne⟩
        have h0 : Tendsto (fun m : ℕ => (ε / 2) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)
        have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [ht] using (tendsto_const_nhds (x := s)).add h1
      have hq : ∀ m, Measurable (fun g => slope (iteratedDeriv n (F · g)) s (t m)) := by
        intro m
        simp only [slope_def_field]
        exact ((ihm _ (htV m)).sub (ihm _ hs)).div_const _
      refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 fun g => ?_)
      rw [iteratedDeriv_succ]
      have hd : DifferentiableAt ℂ (iteratedDeriv n (F · g)) s :=
        (ihd g).differentiableAt (hV.mem_nhds hs)
      exact (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).comp hlim
end GlobalTheory
