-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:13:03.167817+00:00
-- url     : https://prove2.me/submissions/604bca9e-21d8-4f3c-baee-c7222c4bd9b5

import Mathlib
import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) (k : Nat) :
    ∀ xs : List Bool, 0 ≤ oddKrawCert a b k xs := by
  intro xs
  cases xs with
  | nil => simp [oddKrawCert]
  | cons bit xs =>
    simp only [oddKrawCert]
    cases bit <;> simp <;> exact mul_self_nonneg _
