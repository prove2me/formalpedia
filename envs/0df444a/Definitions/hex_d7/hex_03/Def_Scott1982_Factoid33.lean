-- Prove2me | Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
-- name    : Scott1982_Factoid33
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:13.205945+00:00
-- url     : https://prove2.me/theorems/d703866e-d6da-52b0-b9ff-274ee0417503
-- title:
--   Factoid33
-- statement:
--   Definitions and structural lemmas for Factoid33, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid33.lean

import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii

set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def botElement : sys.Element where
  carrier := {X | sys.Ent {sys.bot} X}
  consistent := by
    intro Y hY
    have hbot : ({sys.bot} : Finset α) ∈ sys.Con := sys.con_sing sys.bot
    have hEnt : sys.EntSet {sys.bot} Y := fun X hX => hY (Finset.mem_coe.2 hX)
    have hunion : {sys.bot} ∪' Y ∈ sys.Con := proposition_2_3_ii sys hbot hEnt
    exact sys.con_subset hunion (subset_funion_right _ _)
  closed := by
    intro Y a hY hEnt
    have hbot : ({sys.bot} : Finset α) ∈ sys.Con := sys.con_sing sys.bot
    have hYcon : Y ∈ sys.Con := by
      have hEntY : sys.EntSet {sys.bot} Y := fun X hX => hY (Finset.mem_coe.2 hX)
      exact sys.con_subset (proposition_2_3_ii sys hbot hEntY) (subset_funion_right _ _)
    exact sys.ent_trans hbot hYcon (fun y hy => hY (Finset.mem_coe.2 hy)) hEnt
end InfoSys
end Scott1982


