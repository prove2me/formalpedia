-- Prove2me | Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
-- name    : Scott1982_Factoid36
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:40.173585+00:00
-- url     : https://prove2.me/theorems/e39ebfd5-ed55-586f-93b8-f4b583f077cb
-- title:
--   Factoid36
-- statement:
--   Definitions and structural lemmas for Factoid36, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def approxUnion (x : sys.Element) : Set α :=
  {a | ∃ (u : Finset α) (hu : u ∈ sys.Con),
    ↑u ⊆ x.carrier ∧ a ∈ (sys.closure u hu).carrier}
end InfoSys
end Scott1982


