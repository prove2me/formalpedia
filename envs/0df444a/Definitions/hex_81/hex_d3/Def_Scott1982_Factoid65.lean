-- Prove2me | Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
-- name    : Scott1982_Factoid65
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:12:50.628138+00:00
-- url     : https://prove2.me/theorems/81d33828-1f9c-5075-806d-170cbe22b998
-- title:
--   Factoid65
-- statement:
--   Definitions and structural lemmas for Factoid65, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
def unitSystem : InfoSys PUnit where
  bot := ⟨⟩
  Con := Set.univ
  Ent := fun _ _ => True
  con_subset := by
    intro u v _ _
    exact trivial
  con_sing := by
    intro _
    exact trivial
  ent_con := by
    intro u a _
    exact trivial
  ent_bot := by
    intro u _
    exact trivial
  ent_refl := by
    intro u a _ _
    exact trivial
  ent_trans := by
    intro u v c _ _ _ _
    exact trivial
namespace ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}
end ApproximableMap
end InfoSys
end Scott1982


