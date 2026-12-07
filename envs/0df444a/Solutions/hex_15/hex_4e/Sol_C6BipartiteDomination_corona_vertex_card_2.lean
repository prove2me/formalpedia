-- Prove2me | solution 2 for C6BipartiteDomination.corona_vertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:15.583383+00:00
-- url     : https://prove2.me/submissions/f4ee9635-a5a3-43ba-bd56-bdaa95b627a5

import Definitions.hex_16.hex_d6.Def_C6BipartiteDomination_MainResults
import Definitions.hex_ff.hex_04.Def_C6BipartiteDomination_Corona
import Definitions.hex_97.hex_89.Def_C6BipartiteDomination_ExtremalResults
set_option autoImplicit true
open C6BipartiteDomination
open Finset
open Classical
theorem solution : Fintype.card CoronaVertex = 15 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
