-- Prove2me | solution 1 for BlumeMayle2026.corollary4
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:34:55.718008+00:00
-- url     : https://prove2.me/submissions/71ac259c-9eae-41d1-b868-91835b8369f7

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_39.hex_3a.Thm_BlumeMayle2026_prop11
import Theorems.hex_38.hex_5d.Thm_BlumeMayle2026_lemma13
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution (n : ℕ) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + 320)) :
    Jump n 320 ↔ ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧
      (p + 18).Prime ∧ (p + 20).Prime ∧ n = p * (p + 12) * (p + 18) := by
  have P := prop11 n 320 (by norm_num) hn hnh
  constructor
  · intro hj
    obtain ⟨p, b, c, d, e, f, h0, hbc, hcd, hde, hef, h1, h2, hp, hpb, hpc, hpd, hpe, hpf, hn',
      hnh'⟩ := P.1.1 hj
    obtain ⟨hz, eb, ec, ed, ee, ef⟩ :=
      P.2 p b c d e f h0 hbc hcd hde hef h1 h2 hp hpb hpc hpd hpe hpf hn' hnh'
    obtain ⟨l1, l2, -⟩ :=
      lemma13 b c d e f p eb ec ed ee ef h0 hbc hcd hde hef h1 h2 hp hpb hpc hpd hpe hpf
    -- `bcf = 320` with `bc ≥ 16` and `f ≥ 20` forces `f = 20`, `bc = 16`, hence `(b, c) = (2, 8)`.
    obtain rfl : f = 20 := by nlinarith
    have hbc16 : b * c = 16 := by omega
    have : b ≤ 3 := by nlinarith
    obtain ⟨k, rfl⟩ := eb
    obtain rfl : k = 1 := by omega
    obtain rfl : c = 8 := by omega
    obtain rfl : d = 12 := by
      have : d ≤ 19 := by omega
      interval_cases d <;> omega
    obtain rfl : e = 18 := by omega
    exact ⟨p, hp, hpb, hpc, hpd, hpe, hpf, hn'⟩
  · rintro ⟨p, hp, h1, h2, h3, h4, h5, rfl⟩
    exact P.1.2 ⟨p, 2, 8, 12, 18, 20, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hp, h1, h2, h3, h4, h5, rfl, by ring⟩
