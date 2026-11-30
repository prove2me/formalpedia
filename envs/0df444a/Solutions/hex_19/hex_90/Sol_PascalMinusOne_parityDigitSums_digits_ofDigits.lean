-- Prove2me | solution 1 for PascalMinusOne.parityDigitSums_digits_ofDigits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:21:55.270297+00:00
-- url     : https://prove2.me/submissions/ca9fccb4-ded7-4481-8064-2253c04ed562

import Definitions.hex_13.hex_04.Def_PascalMinusOne_Basic
import Definitions.hex_93.hex_40.Def_PascalMinusOne_Digits
import Definitions.hex_06.hex_f6.Def_PascalMinusOne_Kummer
import Definitions.hex_9e.hex_87.Def_PascalMinusOne_SignedTokens
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.List.GetD
import Definitions.hex_e1.hex_41.Def_PascalMinusOne_MinusOne
import Theorems.hex_c3.hex_52.Thm_PascalMinusOne_parityDigitSums_digitsAppend

set_option autoImplicit true
open PascalMinusOne
namespace PascalMinusOne
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {L : List ℕ}
    (hL : ∀ d ∈ L, d < p) :
    parityDigitSums (Nat.digits p (Nat.ofDigits p L)) = parityDigitSums L := by
  have hinv :
      Nat.digitsAppend p L.length (Nat.ofDigits p L) = L :=
    (Nat.setInvOn_digitsAppend_ofDigits (by omega : 1 < p) L.length).1 ⟨rfl, hL⟩
  calc
    parityDigitSums (Nat.digits p (Nat.ofDigits p L)) =
        parityDigitSums (Nat.digitsAppend p L.length (Nat.ofDigits p L)) :=
      (parityDigitSums_digitsAppend p L.length (Nat.ofDigits p L)).symm
    _ = parityDigitSums L := congrArg parityDigitSums hinv
end PascalMinusOne
