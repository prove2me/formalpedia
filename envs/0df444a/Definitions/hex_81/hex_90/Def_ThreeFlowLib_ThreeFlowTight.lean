-- Prove2me | Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
-- name    : ThreeFlowLib_ThreeFlowTight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:15:27.762493+00:00
-- url     : https://prove2.me/theorems/8190226c-dcb1-5a5d-830e-3bb13b53e82b
-- title:
--   Three Flow Tight
-- statement:
--   Definitions and structural lemmas for Three Flow Tight, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
noncomputable def contrRoot (I : Inst V E) (A : Finset V) (g : E → ZMod 3) : Inst V E :=
  ⟨contrM I.M (I.S \ A) I.z, insert I.z A, I.z,
    fun v => if v = I.z then I.bs (I.S \ A) else if v ∈ A then I.β v else 0, g⟩
section contrRoot
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
end contrRoot
end Inst
end ThreeFlow


