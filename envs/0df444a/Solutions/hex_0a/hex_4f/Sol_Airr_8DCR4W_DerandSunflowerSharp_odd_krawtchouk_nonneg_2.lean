-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:34:21.487382+00:00
-- url     : https://prove2.me/submissions/5d3fe21c-fc6d-4048-a186-ccc8b9fc7b79

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_22.hex_5b.Thm_Airr_8DCR4W_DerandSunflowerSharp_int_mul_self_nonneg

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) (k : Nat) :
    ∀ xs : List Bool, 0 ≤ oddKrawCert a b k xs
  | [] => Int.le_refl 0
  | false :: xs => by
    unfold oddKrawCert
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact int_mul_self_nonneg _
  | true :: _ => by
    unfold oddKrawCert
    simp only [↓reduceIte, Int.zero_mul]
    exact Int.le_refl 0
