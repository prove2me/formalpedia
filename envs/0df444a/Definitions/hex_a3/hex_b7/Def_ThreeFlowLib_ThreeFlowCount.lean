-- Prove2me | Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
-- name    : ThreeFlowLib_ThreeFlowCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:36:25.050296+00:00
-- url     : https://prove2.me/theorems/a3b71b00-7635-545f-9c96-cfb0ea9d82bb
-- title:
--   Three Flow Count
-- statement:
--   Definitions and structural lemmas for Three Flow Count, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
end ThreeFlow


