-- Prove2me | solution 3 for WeakGoldbach.prime_in_4e18_window_1e26_to_8875e30
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:28:14.889477+00:00
-- url     : https://prove2.me/submissions/0098de1b-1a1d-4fd5-8d96-55262afdca9e

import Mathlib
import Theorems.hex_93.hex_d3.Thm_WeakGoldbach_prime_in_4e18_window_to_8875e30
theorem solution (x : ℕ) (hxl : 10 ^ 26 ≤ x)
    (hx : x ≤ 8875694145621773516800000000000 - 4 * 10 ^ 18) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p :=
  WeakGoldbach.prime_in_4e18_window_to_8875e30 x hx
