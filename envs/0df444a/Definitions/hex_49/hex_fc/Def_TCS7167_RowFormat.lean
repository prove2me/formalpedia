-- Prove2me | Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat
-- name    : TCS7167_RowFormat
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:18:36.134041+00:00
-- url     : https://prove2.me/theorems/49fc6584-e5dc-55bd-a9f4-266aa7b6c1c6
-- title:
--   Row packet format for the packed modular subset-sum evaluator
-- statement:
--   At the largest fitting level, take the selector prefix and the fixed-width weight rows. Encode the row width by that many true bits and a false delimiter. Each row starts with its selector. Each digit is a true bit followed by its value. A false bit ends the row. Padding is ignored.
-- source:
--   Atlas500/GroupB/Models.lean and Circuits.lean, edition 59bcdc22affdca1f5b84162a707ff9948f276023, https://github.com/vaclavrozhon/atlas/tree/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB. Specialization to the published TCS7167PackedSubsetSum.candidate_fp. The compiler, packet format, clock and arithmetic implementation here are original Lean constructions.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

namespace TCS7167RowMachine
open Atlas500.B

def digits : Word → Word
  | [] => [false]
  | b::bs => true :: b :: digits bs

def packets : List (Bool × Word) → Word
  | [] => []
  | (s,row)::xs => s :: (digits row ++ packets xs)

def encode (m : ℕ) (rows : List (Bool × Word)) :=
  List.replicate m true ++ false :: packets rows

end TCS7167RowMachine

namespace TCS7167Packing
open Atlas500.B TCS7167RowMachine TCS7167PackedSubsetSum

def pairRows (m : ℕ) : Word → Word → List (Bool × Word)
  | [], _ => []
  | s::ss, data => (s, data.take m) :: pairRows m ss (data.drop m)

/-- Pure input formatting. It copies the public weights in input order and
marks the row boundaries and selectors. It performs no subset-sum arithmetic. -/
def formatInput (w : Word) : Word :=
  let k := level w.length
  let n := items k
  let m := width k
  encode m (pairRows m (w.take n) ((w.drop n).take (n*m)))

end TCS7167Packing


