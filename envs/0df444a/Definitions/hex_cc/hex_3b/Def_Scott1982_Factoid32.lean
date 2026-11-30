-- Prove2me | Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
-- name    : Scott1982_Factoid32
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:58.365256+00:00
-- url     : https://prove2.me/theorems/cc3b2420-9c71-5021-9cdb-8bec7c595402
-- title:
--   Factoid32
-- statement:
--   Definitions and structural lemmas for Factoid32, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid32.lean

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
namespace Scott1982
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
end InfoSys
end Scott1982


