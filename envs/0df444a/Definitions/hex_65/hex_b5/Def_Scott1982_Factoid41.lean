-- Prove2me | Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
-- name    : Scott1982_Factoid41
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:39.151181+00:00
-- url     : https://prove2.me/theorems/65b58cb1-b62c-431e-aaba-e35197a9321b
-- title:
--   Factoid41
-- statement:
--   Definitions and structural lemmas for Factoid41, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
set_option autoImplicit true
namespace Scott1982
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def inf (x y : sys.Element) : sys.Element where
  carrier := x.carrier ∩ y.carrier
  consistent := fun Y hY =>
    x.consistent Y (Set.Subset.trans hY Set.inter_subset_left)
  closed := fun Y a hY hEnt =>
    ⟨x.closed Y a (Set.Subset.trans hY Set.inter_subset_left) hEnt,
     y.closed Y a (Set.Subset.trans hY Set.inter_subset_right) hEnt⟩
end InfoSys
end Scott1982


