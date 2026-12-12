-- Prove2me | solution 2 for SubtractionSolitonCore.executable_four_phase_witnesses_k3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:00:03.625607+00:00
-- url     : https://prove2.me/submissions/1f0c1a5d-91f2-4340-9d56-f607134dd59b

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem sound (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → tab.getD n 99 = sg3 b c n := by
  have elem : ∀ M, validSg3Prefix b c tab M = true → ∀ n, n < M → validSg3Entry b c tab n = true := by
    intro M
    induction M with
    | zero => intro _ n hn; omega
    | succ M ih =>
      intro h n hn
      simp only [validSg3Prefix, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
      · exact ih h.2 n h1
      · subst h1; exact h.1
  have he := elem M h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    have hv := he n hn
    unfold validSg3Entry at hv
    rw [sg3]
    by_cases h0 : n = 0
    · subst h0; simpa using hv
    · simp only [h0, if_false, beq_iff_eq] at hv ⊢
      rw [hv]
      have e1 := ih (n-1) (by omega) (by omega)
      have e2 : (if 1 ≤ b ∧ b ≤ n then tab.getD (n - b) 99 else 99) = (if 1 ≤ b ∧ b ≤ n then sg3 b c (n - b) else 99) := by
        by_cases hb : 1 ≤ b ∧ b ≤ n
        · simp only [hb, and_self, if_true]; exact ih (n-b) (by omega) (by omega)
        · simp only [hb, if_false]
      have e3 : (if 1 ≤ c ∧ c ≤ n then tab.getD (n - c) 99 else 99) = (if 1 ≤ c ∧ c ≤ n then sg3 b c (n - c) else 99) := by
        by_cases hb : 1 ≤ c ∧ c ≤ n
        · simp only [hb, and_self, if_true]; exact ih (n-c) (by omega) (by omega)
        · simp only [hb, if_false]
      rw [e1, e2, e3]

def t14 : List Nat := [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 3, 2, 0, 1, 0, 1]
def t39 : List Nat := [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0]

theorem solution :
    (validSg3Prefix 6 14 wPhase1 58 = true ∧ checkTabPeriod wPhase1 38 5 14 = true) ∧
    (sg3 6 14 37 = 3 ∧ sg3 6 14 42 = 1 ∧ sg3 6 14 36 = 2 ∧ sg3 6 14 41 = 0) ∧
    (validSg3Prefix 6 19 wPhase2 45 = true ∧ checkTabPeriod wPhase2 0 25 19 = true) ∧
    (validSg3Prefix 6 29 wPhase3 37 = true ∧ checkTabPeriod wPhase3 0 7 29 = true) ∧
    (sg3 6 39 39 = 2 ∧ sg3 6 39 40 = 0 ∧ sg3 6 39 41 = 1 ∧
     sg3 6 39 42 = 0 ∧ sg3 6 39 43 = 1 ∧ sg3 6 39 44 = 0) := by
  have h14 : validSg3Prefix 6 14 t14 43 = true := by decide +kernel
  have h39 : validSg3Prefix 6 39 t39 45 = true := by decide +kernel
  have s14 := sound 6 14 t14 43 h14
  have s39 := sound 6 39 t39 45 h39
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← s14 37 (by omega)]; decide +kernel
    · rw [← s14 42 (by omega)]; decide +kernel
    · rw [← s14 36 (by omega)]; decide +kernel
    · rw [← s14 41 (by omega)]; decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← s39 39 (by omega)]; decide +kernel
    · rw [← s39 40 (by omega)]; decide +kernel
    · rw [← s39 41 (by omega)]; decide +kernel
    · rw [← s39 42 (by omega)]; decide +kernel
    · rw [← s39 43 (by omega)]; decide +kernel
    · rw [← s39 44 (by omega)]; decide +kernel
