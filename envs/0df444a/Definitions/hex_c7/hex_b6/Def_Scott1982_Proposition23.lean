-- Prove2me | Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
-- name    : Scott1982_Proposition23
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:41.842257+00:00
-- url     : https://prove2.me/theorems/c7b6564b-e716-5b31-87ce-ec80cf780647
-- title:
--   Proposition23
-- statement:
--   Definitions and structural lemmas for Proposition23, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
end InfoSys
end Scott1982


