-- Prove2me | solution 1 for MultiAccessLogspace.Halting.definition_3_1_ruler_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:28:19.673985+00:00
-- url     : https://prove2.me/submissions/f9b7b9e0-d405-4713-b647-56c515a74cd0

import Mathlib
import Definitions.hex_3a.hex_7e.Def_MAH_Ruler
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

open MultiAccessLogspace.Halting in
theorem solution (b d : ℕ) (hb : 1 ≤ b) :
    (ruler b d).length = b ^ d - 1 ∧ IsHyporuler b d (ruler b d) ∧ IsHyperruler b d (ruler b d) := by
  induction d with
  | zero => simp [ruler, IsHyporuler, IsHyperruler]
  | succ d ih =>
    obtain ⟨hlen, hhypo, hhyper⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have key : ∀ m : ℕ, 1 ≤ m →
          (List.intercalate [d + 1] (List.replicate m (ruler b d))).length =
            m * (ruler b d).length + (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          rcases Nat.eq_zero_or_pos m with rfl | hm'
          · simp
          · rw [List.replicate_succ, List.intercalate_cons_of_ne_nil (by
                intro h; simp at h; omega)]
            simp only [List.length_append, List.length_singleton, ihm hm']
            have : m - 1 + 1 = m := by omega
            rw [Nat.succ_mul]; omega
      simp only [ruler]
      rw [key b hb, hlen, pow_succ]
      have h1 : 1 ≤ b ^ d := Nat.one_le_pow _ _ hb
      rw [Nat.mul_sub, mul_one, mul_comm b (b ^ d)]
      have h2 : b ≤ b ^ d * b := by nlinarith
      omega
    · refine ⟨List.replicate b (ruler b d), ?_, by simp, ?_, rfl⟩
      · intro h; simp at h; omega
      · intro B hB; rw [List.eq_of_mem_replicate hB]; exact hhypo
    · refine ⟨List.replicate b (ruler b d), [], by simp, ?_, by simp, by simp [ruler]⟩
      intro B hB; rw [List.eq_of_mem_replicate hB]; exact hhyper
