-- Prove2me | solution 1 for Nishibuchi2026.dirichlet_q
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:36:46.394375+00:00
-- url     : https://prove2.me/submissions/8afd74a7-b710-4a73-acda-f1171ec98d4c

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib
namespace Nishibuchi2026

open Finset

theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    {n : ℕ | 1 ≤ n ∧ (15 * N * n + 1).Prime}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hq : 15 * N ≠ 0 := by omega
  obtain ⟨p, hpgt, hpp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (15 * N * (b + 1) + 1) hq (Nat.coprime_one_left _)
  have h1 : 1 ≤ p := hpp.one_lt.le
  have hdvd : 15 * N ∣ p - 1 := (Nat.modEq_iff_dvd' h1).1 hmod.symm
  obtain ⟨n, hn⟩ := hdvd
  have e : 15 * N * (b + 1) = 15 * N * b + 15 * N := by ring
  have hmem : n ∈ {n : ℕ | 1 ≤ n ∧ (15 * N * n + 1).Prime} := by
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hn; omega
      · exact h0
    · have h2 : 15 * N * n + 1 = p := by omega
      rw [h2]; exact hpp
  have h3 := hb hmem
  have h4 : 15 * N * n ≤ 15 * N * b := Nat.mul_le_mul_left _ h3
  omega

end Nishibuchi2026

