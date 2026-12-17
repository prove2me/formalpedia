-- Prove2me | Definitions.hex_80.hex_2c.Def_Sublemma_Rem_oeis_a243516
-- name    : Sublemma_Rem_oeis_a243516
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:21.03279+00:00
-- url     : https://prove2.me/theorems/802ce759-0cdf-5769-b684-124d5289c60f
-- title:
--   Helpers for oeis:a243516
-- statement:
--   Lean definitions for Generating function and closed form for OEIS A243516.
--
--   Source: https://oeis.org/A243516
-- source:
--   https://oeis.org/A243516

import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

namespace Problem

/-- The largest letter used, the penultimate letter, and the last letter. -/
abbrev WordState := Fin 8 × Fin 8 × Fin 8

def allowed (s : WordState) : List (Fin 8) :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun z =>
    decide (z.val ≤ s.1.val + 1 ∧ (s.2.1 = s.2.2 ∨ (z ≠ s.2.1 ∧ z ≠ s.2.2)))

def advance (s : WordState) (z : Fin 8) : WordState :=
  (max s.1 z, s.2.2, z)

/-- Suffixes in the literal enumeration of admissible arrays. -/
def suffixes (s : WordState) : ℕ → List (List (Fin 8))
  | 0 => [[]]
  | k + 1 => (allowed s).flatMap fun z => (suffixes (advance s z) k).map (z :: ·)

/-- For positive n, add n+1 letters to the initial zero to count length n+2 arrays. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (suffixes (0, 0, 0) (n + 1)).length

open PowerSeries

end Problem


