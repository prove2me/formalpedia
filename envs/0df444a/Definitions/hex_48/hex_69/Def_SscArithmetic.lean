-- Prove2me | Definitions.hex_48.hex_69.Def_SscArithmetic
-- name    : SscArithmetic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.11578+00:00
-- url     : https://prove2.me/theorems/4869498b-7573-53d8-a9f4-901b4fb820a3
-- title:
--   Single-tape binary addition
-- statement:
--   An eight-state machine scans two interleaved little-endian bit lanes. It retains the first operand, writes the sum into the second lane, and records the overflow bit in its final state.

import Definitions.hex_9b.hex_b7.Def_SscCounter

namespace Ssc

/-- Little-endian input lanes: the augend is retained, and the addend is overwritten. -/
def pairWord (pairs : List (Bool × Bool)) : List Symbol :=
  pairs.flatMap (fun p => [bit p.1,bit p.2])

def bitSum (a b carry : Bool) := (a ^^ b) ^^ carry
def bitCarry (a b carry : Bool) := (a && b) || (carry && (a || b))

def addPairs : List (Bool × Bool) → Bool → List (Bool × Bool) × Bool
  | [], c => ([],c)
  | (a,b)::rest, c =>
    let next := addPairs rest (bitCarry a b c)
    ((a,bitSum a b c)::next.1,next.2)

def addRead (carry : Bool) : Fin 8 := if carry then 1 else 0
def addRemember (carry a : Bool) : Fin 8 :=
  if carry then (if a then 5 else 4) else (if a then 3 else 2)
def addMove (carry : Bool) : Fin 8 := if carry then 7 else 6

/-- Read an augend bit, write the sum in the second lane, then move to the next pair.
The last carry stays in the halting state at the separator. -/
def addMachine : Machine 7 := fun state sym =>
  if state.val < 2 then
    match sym with
    | .zero | .one => some (addRemember (decide (state.val=1)) (decide (sym=.one)), .move .right)
    | _ => none
  else if state.val < 6 then
    let c := decide (4≤state.val)
    let a := decide (state.val%2=1)
    let b := decide (sym=.one)
    match sym with
    | .zero | .one => some (addMove (bitCarry a b c), .write (bit (bitSum a b c)))
    | _ => none
  else some (addRead (decide (state.val=7)),.move .right)

def arithmeticCfg (state : Fin 8) (L R : List Symbol) (p : ℤ) : Cfg 7 × ℤ :=
  (⟨state,Turing.Tape.mk₂ L R⟩,p)

end Ssc


