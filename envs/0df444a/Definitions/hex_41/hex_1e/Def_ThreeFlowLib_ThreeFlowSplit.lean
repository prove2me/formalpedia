-- Prove2me | Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
-- name    : ThreeFlowLib_ThreeFlowSplit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:12:59.167506+00:00
-- url     : https://prove2.me/theorems/411e069b-b17c-5ca6-83a7-21dfd6bbead8
-- title:
--   Three Flow Split
-- statement:
--   Definitions and structural lemmas for Three Flow Split, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
end Inst
end ThreeFlow


