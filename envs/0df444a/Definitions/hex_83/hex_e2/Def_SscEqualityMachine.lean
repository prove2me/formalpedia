-- Prove2me | Definitions.hex_83.hex_e2.Def_SscEqualityMachine
-- name    : SscEqualityMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:52.222561+00:00
-- url     : https://prove2.me/theorems/83e21a76-e381-5430-b490-885a97d6357c
-- title:
--   Finite-control TM for an equality vertex
-- statement:
--   The single-tape machine scans the input once. A separator resets its two flags, and the blank after the trailing port bits triggers the writing of the one-bit equality answer.

import Definitions.hex_69.hex_63.Def_SscTensor
import Definitions.hex_e6.hex_0f.Def_SscTapes

namespace Ssc

def equalityState (seen : Bool × Bool) : Fin 8 :=
  if seen.1 then (if seen.2 then 3 else 1) else (if seen.2 then 2 else 0)

def equalityObserve (seen : Bool × Bool) : Symbol → Bool × Bool
  | .zero => (true,seen.2)
  | .one => (seen.1,true)
  | .sep | .blank => (false,false)

/-- Keep the set of bits seen since the most recent separator. A blank ends the input. -/
def equalityMachine : Machine 7 := fun q sym =>
  if q.val<4 then
    match sym with
    | .blank => some (4,.write (bit (decide (q.val≠3))))
    | .sep => some (0,.move .right)
    | .zero => some (if q.val≥2 then 3 else 1,.move .right)
    | .one => some (if q.val=1 ∨ q.val=3 then 3 else 2,.move .right)
  else if q=4 then some (5,.move .right)
  else if q=5 then some (6,.write .sep)
  else if q=6 then some (7,.move .left)
  else none

end Ssc


