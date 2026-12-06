-- Prove2me | Definitions.hex_9b.hex_b7.Def_SscCounter
-- name    : SscCounter
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.135434+00:00
-- url     : https://prove2.me/theorems/9bb7a1b6-def7-5c36-abf4-22439e2a1931
-- title:
--   Single-tape binary assignment enumeration
-- statement:
--   A five-state deterministic Turing machine visits little-endian assignments in increasing order between two separators, then halts on overflow.

import Definitions.hex_e6.hex_0f.Def_SscTapes
import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc

/-- State 1 marks a complete little-endian word. State 2 propagates a carry, state 3 moves
to the next bit and state 4 returns to the left separator. Overflow halts at the right separator. -/
def assignmentCounter : Machine 4 := fun q x =>
  if q=0 then some (1,.move .right)
  else if q=1 then some (2,.write x)
  else if q=2 then
    match x with
    | .one => some (3,.write .zero)
    | .zero => some (4,.write .one)
    | _ => none
  else if q=3 then some (2,.move .right)
  else if x = .sep then some (1,.move .right) else some (4,.move .left)

def counterCfg (state : Fin 5) (left right : List Symbol) (pos : ℤ) : Cfg 4 × ℤ :=
  (⟨state,Turing.Tape.mk₂ left right⟩,pos)

def counterVisit (bits : List Bool) : Cfg 4 × ℤ :=
  counterCfg 1 [.sep] (bits.map bit ++ [.sep]) 1

def counterInput (n : ℕ) : List Symbol := .sep :: (List.replicate n .zero ++ [.sep])

def nextBits : List Bool → Option (List Bool)
  | [] => none
  | false :: xs => some (true :: xs)
  | true :: xs => (nextBits xs).map (false :: ·)

end Ssc


