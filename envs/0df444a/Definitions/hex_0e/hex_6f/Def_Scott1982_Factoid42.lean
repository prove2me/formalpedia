-- Prove2me | Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
-- name    : Scott1982_Factoid42
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:54.861169+00:00
-- url     : https://prove2.me/theorems/0e6f4330-a064-5275-b85b-df4d3bfb663d
-- title:
--   Factoid42
-- statement:
--   Definitions and structural lemmas for Factoid42, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
namespace Scott1982
namespace InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
def familyInfCarrier (S : Set sys.Element) : Set α :=
  {a | ∀ x ∈ S, a ∈ x.carrier}
def familyInf (S : Set sys.Element) (hne : S.Nonempty) : sys.Element where
  carrier := sys.familyInfCarrier S
  consistent := by
    intro Y hY
    obtain ⟨x₀, hx₀⟩ := hne
    have hYx : (Y : Set α) ⊆ x₀.carrier := fun a ha => (hY ha) x₀ hx₀
    exact x₀.consistent Y hYx
  closed := by
    intro Y a hY hEnt x hx
    have hYx : (Y : Set α) ⊆ x.carrier := fun b hb => (hY hb) x hx
    exact x.closed Y a hYx hEnt
end InfoSys
end Scott1982


