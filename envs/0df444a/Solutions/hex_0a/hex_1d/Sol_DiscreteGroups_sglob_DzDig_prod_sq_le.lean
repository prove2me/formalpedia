-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.prod_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:01:23.609874+00:00
-- url     : https://prove2.me/submissions/eb71eea8-aa69-4299-b7da-52ef632f6a73

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Theorems.hex_93.hex_db.Thm_DiscreteGroups_sglob_DzDig_card_primes_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → s.Nonempty →
    (∏ q ∈ s, q) ^ 2 ≤ 4 * (2 * #s - 1) * (∏ q ∈ s, (q - 1)) ^ 2 := by
  intro s
  induction s using Finset.induction_on_max
  · intro _ hne
    exact absurd hne (by simp)
  next a s hlt ih =>
    intro hs _
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha2 := (hs a (mem_insert_self a s)).two_le
    have hle : ∀ q ∈ insert a s, q ≤ a := by
      intro q hq
      rcases mem_insert.mp hq with h | h
      · omega
      · exact (hlt q h).le
    have hcard := card_primes_le hs hle ha2
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    rw [card_insert_of_notMem ha] at hcard
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [show b + 1 - 1 = b by omega]
    rcases s.eq_empty_or_nonempty with hs0 | hsne
    · subst hs0
      rw [prod_empty, prod_empty, card_empty]
      norm_num <;> nlinarith [ha2]
    · have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      have ih' := ih hs' hsne
      have hs1 : 1 ≤ #s := card_pos.mpr hsne
      obtain ⟨m, hm⟩ : ∃ m, #s = m + 1 := ⟨#s - 1, by omega⟩
      rw [hm] at ih' hcard
      rw [hm]
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at ih'
      rw [show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega]
      have hb : 2 * m + 2 ≤ b := by omega
      have h2 : (b + 1) ^ 2 * (2 * m + 1) ≤ (2 * m + 3) * b ^ 2 := by
        have := Nat.mul_le_mul_right b hb
        nlinarith
      calc ((b + 1) * ∏ q ∈ s, q) ^ 2 = (b + 1) ^ 2 * (∏ q ∈ s, q) ^ 2 := by ring
        _ ≤ (b + 1) ^ 2 * (4 * (2 * m + 1) * (∏ q ∈ s, (q - 1)) ^ 2) := Nat.mul_le_mul_left _ ih'
        _ = 4 * ((b + 1) ^ 2 * (2 * m + 1)) * (∏ q ∈ s, (q - 1)) ^ 2 := by ring
        _ ≤ 4 * ((2 * m + 3) * b ^ 2) * (∏ q ∈ s, (q - 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = 4 * (2 * m + 3) * (b * ∏ q ∈ s, (q - 1)) ^ 2 := by ring
end DiscreteGroups.sglob.DzDig
