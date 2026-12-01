-- Prove2me | Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
-- name    : ThreeFlowLib_ThreeFlowAbsorb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:34:49.941168+00:00
-- url     : https://prove2.me/theorems/7c47f5f5-77e2-541c-8493-6d8ee8416bb5
-- title:
--   Three Flow Absorb
-- statement:
--   Definitions and structural lemmas for Three Flow Absorb, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
variable {I : Inst V E}
noncomputable def absorbVal (I : Inst V E) (x : V) (e : E) : ZMod 3 :=
  if e ∈ I.M.cut {I.z} then I.D e else if e ∈ I.M.cut {x} then outVal I.M x e else 1
end Inst
end ThreeFlow


