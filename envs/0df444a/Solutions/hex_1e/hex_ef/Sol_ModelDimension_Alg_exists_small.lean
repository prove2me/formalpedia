-- Prove2me | solution 1 for ModelDimension.Alg.exists_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:32.976742+00:00
-- url     : https://prove2.me/submissions/0cb70706-b804-478a-bec8-8bac7f7aeda6

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]
namespace ModelDimension.Alg
theorem _root_.solution {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {ι : Type} (S : Finset ι) (z : ι → K) :
    ∃ N : ℕ, π ^ N ≠ 0 ∧ ∀ k ∈ S, ‖π ^ N * z k‖ < 1 := by
  have h : ∀ k ∈ S, ∀ᶠ n in atTop, ‖π ^ n * z k‖ < 1 := by
    intro k _
    have ht : Tendsto (fun n : ℕ => π ^ n * z k) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const (z k)
      rwa [zero_mul] at this
    have hn := ht.norm
    rw [norm_zero] at hn
    exact hn.eventually (gt_mem_nhds one_pos)
  have hall : ∀ᶠ n in atTop, ∀ k ∈ S, ‖π ^ n * z k‖ < 1 := (Filter.eventually_all_finset S).2 h
  obtain ⟨N, hN⟩ := hall.exists
  exact ⟨N, pow_ne_zero N h0, hN⟩
end ModelDimension.Alg
