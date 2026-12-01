-- Prove2me | Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
-- name    : ThreeFlowLib_ThreeFlowFlip
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:32:49.580572+00:00
-- url     : https://prove2.me/theorems/f4ed496b-f3be-57ec-83d3-4ee1cb3c8bbc
-- title:
--   Three Flow Flip
-- statement:
--   Definitions and structural lemmas for Three Flow Flip, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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
noncomputable def flip (I : Inst V E) (e : E) : Inst V E :=
  ⟨I.M, I.S, I.z, fun v => I.β v + kappa I.M I.D v e, Function.update I.D e (-I.D e)⟩
noncomputable def outVal (M : MG V E) (x : V) (q : E) : ZMod 3 := -kappa M (fun _ => 1) x q
end Inst
end ThreeFlow


