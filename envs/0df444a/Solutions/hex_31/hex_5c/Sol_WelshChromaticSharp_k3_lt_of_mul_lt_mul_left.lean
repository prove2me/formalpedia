-- Prove2me | solution 1 for WelshChromaticSharp.k3_lt_of_mul_lt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:06:08.758848+00:00
-- url     : https://prove2.me/submissions/1b77d2e1-4c00-4c72-a155-370dc8fb88ea

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have := Nat.mul_le_mul_left c hge
    omega
