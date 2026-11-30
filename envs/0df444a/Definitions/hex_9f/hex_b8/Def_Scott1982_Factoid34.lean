-- Prove2me | Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
-- name    : Scott1982_Factoid34
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:18.786138+00:00
-- url     : https://prove2.me/theorems/9fb831c8-9df1-5f72-82c8-58c6a88c7707
-- title:
--   Factoid34
-- statement:
--   Definitions and structural lemmas for Factoid34, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
set_option autoImplicit true
namespace Scott1982
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def IsTotal (x : sys.Element) : Prop := ∀ y, x ≤ y → y ≤ x
def AllConsistent : Prop := ∀ u : Finset α, u ∈ sys.Con
def topElement (h : sys.AllConsistent) : sys.Element where
  carrier := Set.univ
  consistent := fun Y _ => h Y
  closed := fun _ _ _ _ => trivial
end InfoSys
end Scott1982


