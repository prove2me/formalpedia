-- Prove2me | Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
-- name    : ThreeFlowLib_ThreeFlowSix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:38:29.608821+00:00
-- url     : https://prove2.me/theorems/541a1227-4397-5b41-8bc4-f34dfedafbc0
-- title:
--   Three Flow Six
-- statement:
--   Definitions and structural lemmas for Three Flow Six, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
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
section six
noncomputable def wEdges (I : Inst V E) (x : V) : Finset E :=
  (I.M.cut {x}).filter fun e => other I.M x e ≠ I.z
variable (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon) {x : V} (hx : x ∈ I.W)
  (hdx : I.d {x} = 6) (hβx : I.β x = -1) (hN : (wEdges I x).card = 5)
end six
end Inst
end ThreeFlow


