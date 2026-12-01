-- Prove2me | Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
-- name    : ThreeFlowLib_ThreeFlowStuck
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:45:54.58848+00:00
-- url     : https://prove2.me/theorems/bb76006f-22b9-51c9-a1de-980072160c85
-- title:
--   Three Flow Stuck
-- statement:
--   Definitions and structural lemmas for Three Flow Stuck, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
noncomputable def neg (I : Inst V E) : Inst V E := ⟨I.M, I.S, I.z, -I.β, -I.D⟩
def TypeP (d : ℕ) (b : ZMod 3) : Prop := (d = 5 ∧ b = 1) ∨ (d = 6 ∧ b = -1)
def TypeN (d : ℕ) (b : ZMod 3) : Prop := (d = 5 ∧ b = -1) ∨ (d = 6 ∧ b = 1)
end Inst
end ThreeFlow


