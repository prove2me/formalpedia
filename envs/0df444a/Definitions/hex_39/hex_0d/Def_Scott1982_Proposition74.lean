-- Prove2me | Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
-- name    : Scott1982_Proposition74
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:20:17.849535+00:00
-- url     : https://prove2.me/theorems/390ddb9f-1372-5fd1-9d65-85e10ca8d74c
-- title:
--   Proposition74
-- statement:
--   Definitions and structural lemmas for Proposition74, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
namespace ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
end ApproximableMap
end InfoSys
end Scott1982


