-- Prove2me | Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
-- name    : ThreeFlowLib_ThreeFlowLift
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:22:04.18888+00:00
-- url     : https://prove2.me/theorems/69a089be-f2f1-59ab-874f-219aceabdae5
-- title:
--   Three Flow Lift
-- statement:
--   Definitions and structural lemmas for Three Flow Lift, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
def Ends (M : MG V E) (e : E) (a b : V) : Prop :=
  e ∈ M.act ∧ ((M.src e = a ∧ M.tgt e = b) ∨ (M.src e = b ∧ M.tgt e = a))
section Ends
variable {M : MG V E} {e : E} {a b : V}
end Ends
noncomputable def liftPair (M : MG V E) (u : V) (p q : E) (b : V) : MG V E :=
  ⟨M.act.erase q, Function.update M.src p (if M.src p = u then b else M.src p),
    Function.update M.tgt p (if M.tgt p = u then b else M.tgt p)⟩
section liftPair
variable {M : MG V E} {u a b : V} {p q : E}
structure PairData (M : MG V E) (u : V) (p q : E) (a b : V) : Prop where
  hpq : p ≠ q
  hp : Ends M p u a
  hq : Ends M q u b
  hua : u ≠ a
  hub : u ≠ b
  hab : a ≠ b
noncomputable def liftVal (M : MG V E) (u : V) (p q : E) (b : V) (f' : E → ZMod 3) : E → ZMod 3 :=
  Function.update f' q
    (kappa M (fun _ => 1) b q * kappa (liftPair M u p q b) (fun _ => 1) b p * f' p)
end liftPair
end ThreeFlow


