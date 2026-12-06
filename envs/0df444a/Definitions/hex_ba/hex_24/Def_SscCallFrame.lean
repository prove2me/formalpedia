-- Prove2me | Definitions.hex_ba.hex_24.Def_SscCallFrame
-- name    : SscCallFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:46.003516+00:00
-- url     : https://prove2.me/theorems/ba24efed-51f1-5971-a3bf-7373d3b399f2
-- title:
--   A protected single-tape call area
-- statement:
--   A fixed TM duplicates an input word across a marked unary spacer, erases the spacer and enters the copied word.

import Definitions.hex_95.hex_4a.Def_SscCopy
import Definitions.hex_e3.hex_21.Def_SscPost
import Definitions.hex_a1.hex_8b.Def_SscTapeInterval

namespace Ssc

/-- Starting at a unary zero spacer, erase it and stop at the first different symbol. -/
def clearZeros : Machine 1 := fun q x =>
  if q=0 then
    if x=.zero then some (1,.write .blank) else none
  else some (0,.move .right)

def clearCfg (state : Fin 2) (left right : List Symbol) (pos : ℤ) : Cfg 1 × ℤ :=
  (⟨state,Turing.Tape.mk₂ left right⟩,pos)

def frameMachine := sequenceTM copyMachine clearZeros

/-- Tape at the copied word after the intervening zero spacer has been erased. -/
def frameTape (word left : List Symbol) (b : ℕ) : Turing.Tape Symbol :=
  Turing.Tape.mk₂ (List.replicate b .blank++ .blank::word.reverse++left) word

end Ssc


