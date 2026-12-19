-- Prove2me | solution 1 for oeis_a396608_disproof
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T14:04:18.869743+00:00
-- url     : https://prove2.me/submissions/766709fe-59c1-4e37-a42c-36ca51a08751

import Definitions.hex_6f.hex_f6.Def_Eligible
import Definitions.hex_c0.hex_73.Def_OneAt
import Definitions.hex_43.hex_67.Def_bitOffset
import Definitions.hex_a1.hex_5a.Def_bitLength
import Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
import Definitions.hex_02.hex_7f.Def_position
import Definitions.hex_ce.hex_1e.Def_nextPosition
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic








theorem solution :
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v := by
  have bitLength_one : bitLength 1 = 1 := rfl
  have bitLength_two : bitLength 2 = 2 := rfl
  have pos1 : position 1 = (1, 0) := by norm_num [position, nextPosition]
  have pos3 : position 3 = (0, -1) := by norm_num [position, nextPosition]
  have leading_oneat : ∀ (v start : ℕ), 0 < v → OneAt start v start := by
    intro v start hv
    refine ⟨0, ?_, by simp, ?_⟩
    · simp [bitLength]
    · have hne : v ≠ 0 := by omega
      have hidx : bitLength v - 1 - 0 = v.log2 := by simp [bitLength]
      rw [hidx]
      exact Nat.testBit_log2 hne
  have eligible_one_step_one : ∀ (a : ℕ → ℕ), a 0 = 1 → Eligible a 1 2 := by
    intro a ha0
    unfold Eligible
    refine ⟨by norm_num, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j; simp [ha0]
    · intro i hi j hj
      have hi' : i = 0 ∨ i = 1 := by
        simp only [Set.mem_setOf_eq] at hi
        rcases hi with ⟨j, hjb, hOne⟩ | hnew
        · have hj0 : j = 0 := by omega
          subst j; simp [ha0, bitOffset, bitLength_one, OneAt] at hOne; exact Or.inl hOne
        · simp [ha0, bitOffset, bitLength_two, OneAt] at hnew
          rcases hnew with ⟨k, hk, hik, hbit⟩
          by_cases hk0 : k = 0
          · subst k; norm_num at hik; exact Or.inr hik
          · have hk1 : k = 1 := by omega
            subst k; norm_num at hbit
      have hj' : j = 0 ∨ j = 1 := by
        simp only [Set.mem_setOf_eq] at hj
        rcases hj with ⟨kidx, hkb, hOne⟩ | hnew
        · have hkidx0 : kidx = 0 := by omega
          subst kidx; simp [ha0, bitOffset, bitLength_one, OneAt] at hOne; exact Or.inl hOne
        · simp [ha0, bitOffset, bitLength_two, OneAt] at hnew
          rcases hnew with ⟨k, hk, hik, hbit⟩
          by_cases hk0 : k = 0
          · subst k; norm_num at hik; exact Or.inr hik
          · have hk1 : k = 1 := by omega
            subst k; norm_num at hbit
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        norm_num [position, nextPosition, DiagonallyAdjacent]
  have no_eligible_step_two : ∀ (a : ℕ → ℕ), a 0 = 1 → a 1 = 2 → 0 < a 2 → ¬ Eligible a 2 (a 2) := by
    intro a ha0 ha1 hv h
    have hoff1 : bitOffset a 1 = 1 := by simp [bitOffset, bitLength_one, ha0]
    have hoff2 : bitOffset a 2 = 3 := by simp [bitOffset, bitLength_one, bitLength_two, ha0, ha1]
    have hprev : OneAt (bitOffset a 1) (a 1) (bitOffset a 1) := by
      simpa [hoff1, ha1] using (leading_oneat 2 1 (by norm_num))
    have hnew : OneAt (bitOffset a 2) (a 2) (bitOffset a 2) :=
      leading_oneat (a 2) (bitOffset a 2) hv
    have hmemPrev : bitOffset a 1 ∈ {i : ℕ |
        (∃ j : ℕ, j < 2 ∧ OneAt (bitOffset a j) (a j) i) ∨
          OneAt (bitOffset a 2) (a 2) i} := by
      simp only [Set.mem_setOf_eq]
      exact Or.inl ⟨1, by omega, hprev⟩
    have hmemNew : bitOffset a 2 ∈ {i : ℕ |
        (∃ j : ℕ, j < 2 ∧ OneAt (bitOffset a j) (a j) i) ∨
          OneAt (bitOffset a 2) (a 2) i} := by
      simp only [Set.mem_setOf_eq]
      exact Or.inr hnew
    have hbad := h.2.2 (bitOffset a 1) hmemPrev (bitOffset a 2) hmemNew
    rw [hoff1, hoff2, pos1, pos3] at hbad
    norm_num [DiagonallyAdjacent] at hbad
  intro h
  rcases h with ⟨a, ha0, hleast, _⟩
  have h1 := hleast 1 (by omega)
  have hmem1 : a 1 ∈ {v : ℕ | Eligible a 1 v} := h1.1
  have hbound : a 1 ≤ 2 := h1.2 (by simpa [Set.mem_setOf_eq] using (eligible_one_step_one a ha0))
  have hpos : 0 < a 1 := hmem1.1
  have hneq : a 1 ≠ 1 := by
    have hne := hmem1.2.1 0 (by omega)
    rw [ha0] at hne
    intro heq
    exact hne heq.symm
  have ha1 : a 1 = 2 := by omega
  have h2 := hleast 2 (by omega)
  have hpos2 : 0 < a 2 := h2.1.1
  exact no_eligible_step_two a ha0 ha1 hpos2 h2.1
