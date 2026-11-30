-- Prove2me | Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
-- name    : Scott1982_Factoid35
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:19.622066+00:00
-- url     : https://prove2.me/theorems/90f9b7ba-434a-43c7-b651-b639a31de207
-- title:
--   Factoid35
-- statement:
--   Definitions and structural lemmas for Factoid35, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid35.lean

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii

set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def closure (u : Finset α) (hu : u ∈ sys.Con) : sys.Element where
  carrier := {X | sys.Ent u X}
  consistent := by
    intro Y hY
    have hEnt : sys.EntSet u Y := fun X hX => hY (Finset.mem_coe.2 hX)
    exact sys.con_subset (proposition_2_3_ii sys hu hEnt) (subset_funion_right _ _)
  closed := by
    intro Y a hY hEnt
    have hYcon : Y ∈ sys.Con := by
      have hEntY : sys.EntSet u Y := fun X hX => hY (Finset.mem_coe.2 hX)
      exact sys.con_subset (proposition_2_3_ii sys hu hEntY) (subset_funion_right _ _)
    exact sys.ent_trans hu hYcon (fun y hy => hY (Finset.mem_coe.2 hy)) hEnt
end InfoSys
end Scott1982


