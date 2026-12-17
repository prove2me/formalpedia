-- Prove2me | Definitions.hex_e3.hex_60.Def_Sublemma_Rem_oeis_a285972
-- name    : Sublemma_Rem_oeis_a285972
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:29.490691+00:00
-- url     : https://prove2.me/theorems/e360a109-6eed-54e2-a9f1-c9349d7ae289
-- title:
--   Helpers for oeis:a285972
-- statement:
--   Lean definitions for A285972: {10->1}-transform of the Thue-Morse word A010060..
--
--   Source: https://oeis.org/A285972
-- source:
--   https://oeis.org/A285972

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Thue-Morse word A010060: t(i) = binary digit sum of i, mod 2. -/
def tm (i : ℕ) : ℕ := (Nat.digits 2 i).sum % 2

/-- The first L letters t(0), ..., t(L-1) of the Thue-Morse word. -/
def tmWord (L : ℕ) : List ℕ := (List.range L).map tm

/-- Replace each 10 by 1, scanning from left to right. -/
def rep10 : List ℕ → List ℕ
  | 1 :: 0 :: w => 1 :: rep10 w
  | c :: w => c :: rep10 w
  | [] => []

/-- Replace each 01 by 1, scanning from left to right. -/
def rep01 : List ℕ → List ℕ
  | 0 :: 1 :: w => 1 :: rep01 w
  | c :: w => c :: rep01 w
  | [] => []

/-- A285972(n) for n ≥ 1: letter n, counting from 1, of the {10->1}-transform of the Thue-Morse
word, read from the transform of its first 2n+2 letters. -/
def a (n : ℕ) : ℕ := (rep10 (tmWord (2 * n + 2))).getD (n - 1) 0

/-- A285960(m) for m ≥ 1: letter m, counting from 1, of the {01->1}-transform of the Thue-Morse
word, read from the transform of its first 2m+4 letters. -/
def A285960 (m : ℕ) : ℕ := (rep01 (tmWord (2 * m + 4))).getD (m - 1) 0

end Problem


