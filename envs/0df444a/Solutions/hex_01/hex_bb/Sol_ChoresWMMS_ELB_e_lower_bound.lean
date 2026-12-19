-- Prove2me | solution 1 for ChoresWMMS.ELB.e_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:02:11.897059+00:00
-- url     : https://prove2.me/submissions/ede42962-9cd0-4951-9066-f1846f2750d7

import Theorems.hex_41.hex_43.Thm_ChoresWMMS_ELB_ratio_lower_bound
import Theorems.hex_86.hex_08.Thm_ChoresWMMS_ELB_q_tendsto_exp

open Filter Topology

open ChoresWMMS ChoresWMMS.ELB

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (t K : ℕ) (_ : NeZero K), 4 ≤ t ∧ (inst t K).Valid ∧
      NoAllocationBetterThan (inst t K) (Real.exp 1 - ε) := by
  have hev : ∀ᶠ t : ℕ in atTop, Real.exp 1 - ε / 2 < q t ∧ 4 ≤ t := by
    refine (q_tendsto_exp.eventually (lt_mem_nhds ?_)).and (eventually_ge_atTop 4)
    linarith
  obtain ⟨t, hqt, ht⟩ := hev.exists
  have hq0 : 0 ≤ q t := by unfold q g; positivity
  set K : ℕ := ⌈2 * q t * ((t : ℝ) - 1) / ε⌉₊ + 1 with hK
  have hK0 : NeZero K := ⟨by omega⟩
  refine ⟨t, K, hK0, ht, ⟨fun x => ?_, fun x h => ?_⟩, ?_⟩
  · show 0 < weight t x
    unfold weight g
    have : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    split_ifs <;> positivity
  · show 0 ≤ cost x h
    unfold cost; positivity
  · intro A β hβ hA
    have hlb := ratio_lower_bound t ht K β A hA
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hKge : 2 * q t * ((t : ℝ) - 1) / ε ≤ K := by
      have := Nat.le_ceil (2 * q t * ((t : ℝ) - 1) / ε)
      rw [hK]; push_cast; linarith
    have hKge' : 2 * q t * ((t : ℝ) - 1) ≤ ε * K := by
      rw [div_le_iff₀ hε] at hKge; linarith
    have hden : (0:ℝ) < K + t - 1 := by linarith
    -- q K / (K + t - 1) ≥ q - ε/2
    have key : q t - ε / 2 ≤ q t * K / (K + t - 1) := by
      rw [le_div_iff₀ hden]
      have h1 : q t * ((t:ℝ) - 1) ≤ ε / 2 * (K + t - 1) := by
        nlinarith [mul_nonneg hε.le (show (0:ℝ) ≤ t - 1 by linarith)]
      nlinarith
    linarith

