-- Prove2me | Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
-- name    : ThreeFlowLib_ThreeFlowCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:02:46.225485+00:00
-- url     : https://prove2.me/theorems/5d7033e1-6da3-535f-b61e-05bdb83fdb16
-- title:
--   Three Flow Cut
-- statement:
--   Definitions and structural lemmas for Three Flow Cut, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
def Crosses (M : MG V E) (A : Finset V) (e : E) : Prop :=
  e ∈ M.act ∧ ((M.src e ∈ A ∧ M.tgt e ∉ A) ∨ (M.src e ∉ A ∧ M.tgt e ∈ A))
noncomputable def chi (M : MG V E) (A : Finset V) (e : E) : ℕ := if Crosses M A e then 1 else 0
noncomputable def kappa (M : MG V E) (g : E → ZMod 3) (v : V) (e : E) : ZMod 3 :=
  if e ∈ M.act then (if M.tgt e = v then g e else 0) - (if M.src e = v then g e else 0) else 0
def AgreeOff (M M' : MG V E) (F : Finset E) : Prop :=
  ∀ e, e ∉ F → (e ∈ M.act ↔ e ∈ M'.act) ∧ (e ∈ M.act → M.src e = M'.src e ∧ M.tgt e = M'.tgt e)
noncomputable def ebtw (M : MG V E) (X Y : Finset V) : ℕ :=
  (M.act.filter fun e => (M.src e ∈ X ∧ M.tgt e ∈ Y) ∨ (M.src e ∈ Y ∧ M.tgt e ∈ X)).card
end ThreeFlow


