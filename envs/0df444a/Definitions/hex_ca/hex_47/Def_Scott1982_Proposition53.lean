-- Prove2me | Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
-- name    : Scott1982_Proposition53
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:54.241143+00:00
-- url     : https://prove2.me/theorems/ca47dce1-448b-5154-bc1c-5e358a14c6ad
-- title:
--   Proposition53
-- statement:
--   Definitions and structural lemmas for Proposition53, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
namespace ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}
def Le (f g : ApproximableMap A B) : Prop := ∀ ⦃u v⦄, f.rel u v → g.rel u v
end ApproximableMap
end InfoSys
end Scott1982


