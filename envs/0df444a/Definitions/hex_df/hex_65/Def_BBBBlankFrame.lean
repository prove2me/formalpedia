-- Prove2me | Definitions.hex_df.hex_65.Def_BBBBlankFrame
-- name    : BBBBlankFrame
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:28:04.610949+00:00
-- url     : https://prove2.me/theorems/df65b355-5513-5627-bd0f-d7812df1f46f
-- title:
--   B module BB.BlankFrame
-- statement:
--   Busy Beaver startup certificate: from a blank tape, the packed 191-state machine reaches the complete PC 22 frame (including unary registers, padding and finite right tail) in 15,940 physical transitions, and the finite window replay identities for the 3,379 live source sites check by kernel reduction. This is a finite simulation certificate only; the implication N_ZFC <= 191 rests on the arithmetic-soundness assumption, kept explicit and not asserted here. mvp593/math busy-beaver-zfc (ZF191, reduction of Chang's ZF192).
-- source:
--   mvp593/math busy-beaver-zfc/zf191 kernel (Apache-2.0). Retargeted Lean 4.37.0-rc1 -> v4.33.1 (Mathlib 0df444a); decide proofs unchanged.

import Definitions.hex_c5.hex_90.Def_BBBBlank

namespace Replay191

/-- Prepend a run of ones to the low end of a binary tape numeral. -/
def unaryOnes (length tail : Nat) : Nat := ((tail+1) <<< length) - 1

/-- Each register consists of value + 1 ones followed by a zero. -/
def registerFile : List Nat → Nat
  | [] => 0
  | value :: rest => unaryOnes (value+1) (2*registerFile rest)

def sourceFrame (head : Int) (word padding tail : Nat) (registers : List Nat) : Config :=
  let outsideLeft := unaryOnes padding (4 * registerFile registers)
  let left := (List.range 38).foldl (fun l i => 2*l + ((word >>> i) % 2)) outsideLeft
  ⟨156, head, left, (tail <<< 9) + (word >>> 38)⟩

end Replay191


