-- Prove2me | Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
-- name    : ThreeFlowLib_ThreeFlowMove
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:18:30.416008+00:00
-- url     : https://prove2.me/theorems/a55c481c-a9e4-5f2b-9345-bd81265796b2
-- title:
--   Three Flow Move
-- statement:
--   Definitions and structural lemmas for Three Flow Move, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
noncomputable def moveEnd (M : MG V E) (e : E) (u w : V) : MG V E :=
  ⟨M.act, Function.update M.src e (if M.src e = u then w else M.src e),
    Function.update M.tgt e (if M.tgt e = u then w else M.tgt e)⟩
namespace Inst
noncomputable def move (I : Inst V E) (e : E) (u : V) (s : ZMod 3) : Inst V E :=
  ⟨moveEnd I.M e u I.z, I.S, I.z,
    fun v => I.β v - kappa I.M (fun _ => s) v e + kappa (moveEnd I.M e u I.z) (fun _ => s) v e,
    Function.update I.D e s⟩
section move
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
structure EdgeUV (I : Inst V E) (e : E) (u v : V) : Prop where
  act : e ∈ I.M.act
  ne : u ≠ v
  hu : u ≠ I.z
  hv : v ≠ I.z
  ends : (I.M.src e = u ∧ I.M.tgt e = v) ∨ (I.M.src e = v ∧ I.M.tgt e = u)
end move
end Inst
end ThreeFlow


