-- Prove2me | solution 2 for FongoSync.liveAt_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:59:56.832608+00:00
-- url     : https://prove2.me/submissions/15f229ab-ac70-47db-85d3-37858e9597d3

import Definitions.hex_73.hex_4f.Def_FongoSync_View
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
set_option autoImplicit false
open FongoSync
open Classical
variable (sc : Schema) (inp : Inputs)
theorem solution (k : Nat) (g : Gid) :
    liveAt sc inp (k + 1) g ↔ liveAt sc inp k g ∨ rule sc inp (liveAt sc inp k) g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
