-- Prove2me | Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
-- name    : ThreeFlowLib_ThreeFlowMain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:47:01.550535+00:00
-- url     : https://prove2.me/theorems/29291f4a-b6b1-52df-a537-4fee9ee7141b
-- title:
--   Three Flow Main
-- statement:
--   Definitions and structural lemmas for Three Flow Main, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMain.lean

module
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
namespace Inst
variable {V E : Type*} [Fintype V]
end Inst
end ThreeFlow


