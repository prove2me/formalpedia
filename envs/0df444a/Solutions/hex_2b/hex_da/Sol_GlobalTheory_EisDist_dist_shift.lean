-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:56:52.7361+00:00
-- url     : https://prove2.me/submissions/23eaa553-effd-4594-9832-3e687754263e

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution {α : Type} [AddCommMonoid α] (p : ℕ) (hp : 0 < p) (q : ℤ) (g : ℤ → α) :
    ∑ i ∈ range p, g ((q + i) % p) = ∑ k ∈ range p, g k := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have step : ∀ q : ℤ, ∑ i ∈ range (n + 1), g ((q + 1 + i) % ((n + 1 : ℕ) : ℤ)) =
      ∑ i ∈ range (n + 1), g ((q + i) % ((n + 1 : ℕ) : ℤ)) := by
    intro q
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => g ((q + i) % ((n + 1 : ℕ) : ℤ)))]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 2
      push_cast
      ring
    · congr 1
      rw [show q + 1 + ((n : ℕ) : ℤ) = q + ((n + 1 : ℕ) : ℤ) * 1 by push_cast; ring,
        Int.add_mul_emod_self_left]
      simp
  have key : ∀ q : ℤ, ∑ i ∈ range (n + 1), g ((q + i) % ((n + 1 : ℕ) : ℤ)) =
      ∑ i ∈ range (n + 1), g ((0 + i) % ((n + 1 : ℕ) : ℤ)) := by
    intro q
    refine Int.induction_on q rfl ?_ ?_
    · intro i ih
      rw [step]
      exact ih
    · intro i ih
      have h := step (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h]
      exact ih
  rw [key q]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zero_add, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.mp hi)]
end GlobalTheory.EisDist
