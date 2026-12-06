-- Prove2me | Definitions.hex_60.hex_e6.Def_SscBooleanRecordMachine
-- name    : SscBooleanRecordMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.751036+00:00
-- url     : https://prove2.me/theorems/60e6b1e6-68b8-542d-ab46-b434bd6e8a45
-- title:
--   Writing a Boolean residue on the work tape
-- statement:
--   A nine-state one-tape machine stores the supplied truth bit followed by the remaining zero bits of the requested positive precision, using the unary precision as working space.

import Definitions.hex_e6.hex_0f.Def_SscTapes
import Definitions.hex_28.hex_9f.Def_SscInputs

namespace Ssc

/-- Convert a truth bit followed by the unary precision to a little-endian residue.
The initial cell becomes a separator. The machine stops on the first output cell. -/
def booleanRecordMachine : Machine 8 := fun state x =>
  match state.val with
  | 0 => match x with
    | .zero => some (1,.write .sep)
    | .one => some (2,.write .sep)
    | _ => none
  | 1 => some (3,.move .right)
  | 2 => some (4,.move .right)
  | 3 => if x=.one then some (5,.write .zero) else none
  | 4 => if x=.one then some (5,.write .one) else none
  | 5 => some (6,.move .right)
  | 6 => match x with
    | .one => some (5,.write .zero)
    | .sep => some (7,.move .left)
    | _ => none
  | 7 => if x=.sep then some (8,.move .right) else some (7,.move .left)
  | _ => none

def booleanRecordCfg (state : Fin 9) (left right : List Symbol) (pos : ℤ) : Cfg 8 × ℤ :=
  (⟨state,Turing.Tape.mk₂ left right⟩,pos)

end Ssc


