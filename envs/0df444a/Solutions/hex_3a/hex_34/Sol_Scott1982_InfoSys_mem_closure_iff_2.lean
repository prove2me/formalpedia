-- Prove2me | solution 2 for Scott1982.InfoSys.mem_closure_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:54.651864+00:00
-- url     : https://prove2.me/submissions/67cfa1e8-1227-47e9-aab4-1544c188e4ae

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
theorem solution {u : Finset α} (hu : u ∈ sys.Con) {X : α} :
    X ∈ (sys.closure u hu).carrier ↔ sys.Ent u X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
