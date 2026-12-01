-- Prove2me | solution 1 for collatz_coalescence_residual_twentyseven_mod_thirtytwo_without_odd_run_mergers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T20:55:36.655981+00:00
-- url     : https://prove2.me/submissions/a590270b-f679-4f58-b8f2-21a7965e1bd0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Theorems.hex_23.hex_86.Thm_collatz_coalescence_from_two_run_at_any_ordinary_iterate
import Theorems.hex_20.hex_ac.Thm_collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs

theorem solution (n : ℕ)
    (hlarge : 2310000 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  classical
  by_cases h : ∃ t e h d : ℕ,
      let y := collatzStep^[t] n
      let z := 2^e*y+1
      let x := 2^h*(z/3^h)-1
      let w := 2^d*x+1
      let r := w.factorization 3
      3^h ∣ z ∧ 2^r*(w/3^r)-1<n
  · exact collatz_coalescence_from_two_run_at_any_ordinary_iterate n (by omega) h
  · exact collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs n hlarge hclass hmod9 hpreimage h81 h9216 havoid h
