-- Prove2me | Definitions.hex_13.hex_b0.Def_PvsNP_NativeVerdictToHalt
-- name    : PvsNP_NativeVerdictToHalt
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T06:37:36.491889+00:00
-- url     : https://prove2.me/theorems/13b06b4c-8ad9-5c2a-b70f-d22f77db8b6a
-- title:
--   A native transformation from a Boolean output to a halt flag
-- statement:
--   Leave all silent rows unchanged. Replace an output-zero action by a silent halt and any other output action by a stationary self-loop with the same transition key. Keep the table order, input head, work tape count and initial state.
-- source:
--   Native multitape simulation and the recorded power-of-two schedule.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false


namespace PvsNP.NativeVerdictToHalt

open Turing.MultiTapeTM.Universal

/-- Follow silent steps. On zero, halt silently. On any other emission, take
a self-loop with exactly the same key, input position and tape contents. -/
def gateRow (row : Key × Act) : Key × Act :=
  match row.2.output with
  | none => row
  | some value =>
    (row.1, ⟨.zero, [], none, if value = 0 then none else some row.1.state⟩)

def gate (d : Desc) : Desc :=
  {d with table := d.table.map gateRow}

end PvsNP.NativeVerdictToHalt


