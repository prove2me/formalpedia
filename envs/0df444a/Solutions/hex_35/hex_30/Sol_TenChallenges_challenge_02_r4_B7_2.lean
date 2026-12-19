-- Prove2me | solution 2 for TenChallenges.challenge_02_r4_B7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:30:12.87249+00:00
-- url     : https://prove2.me/submissions/e3c47f3d-81cf-4c22-9bfd-ab3e632c7795
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- reduction to GF2/GF3/GF4 excluded-minor lemmas
import Theorems.hex_d3.hex_f5.Thm_TenChallenges_excl_minors_GF2
import Theorems.hex_3b.hex_c8.Thm_TenChallenges_excl_minors_GF3
import Theorems.hex_8f.hex_f7.Thm_TenChallenges_excl_minors_GF4
import Definitions.hex_48.hex_6b.Def_TenChallenges_Challenge_02
set_option autoImplicit false
open TenChallenges

theorem solution : statement_02 4 7 := by
  have mono : ∀ (p m B B' : ℕ) [Fact p.Prime], B ≤ B' →
      ExcludedMinorsAtMost p m B → ExcludedMinorsAtMost p m B' := by
    intro p m B B' _ h ⟨S, hS, hM⟩
    exact ⟨S, hS.trans h, hM⟩
  intro p m hp hm hle
  have h2 : 2 ≤ p := hp.out.two_le
  have hm2 : m ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ m := by omega
    have : 2 ^ 3 ≤ p ^ m := (Nat.pow_le_pow_left h2 3).trans (Nat.pow_le_pow_right (by omega) h3)
    omega
  interval_cases m
  · have hp4 : p ≤ 4 := by simpa using hle
    interval_cases p
    · exact mono 2 1 1 7 (by norm_num) (@excl_minors_GF2 hp)
    · exact mono 3 1 4 7 (by norm_num) (@excl_minors_GF3 hp)
    · exact absurd hp.out (by decide)
  · have hp2 : p ≤ 2 := by
      by_contra hcon
      have : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have : p = 2 := by omega
    subst this
    exact mono 2 2 7 7 le_rfl (@excl_minors_GF4 hp)
