-- Prove2me | Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
-- name    : Scott1982_Definition22
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:22.184164+00:00
-- url     : https://prove2.me/theorems/dead5bad-88ae-4884-b9b8-2010d156fe25
-- title:
--   Definition22
-- statement:
--   Definitions and structural lemmas for Definition22, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Definition22.lean

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
set_option autoImplicit true
namespace Scott1982
namespace InfoSys
universe u
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)
def EntSet (u v : Finset α) : Prop := ∀ X ∈ v, sys.Ent u X
end InfoSys
end Scott1982


