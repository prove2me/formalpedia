-- Prove2me | Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
-- name    : ThreeFlowLib_ThreeFlowForty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:29:09.019701+00:00
-- url     : https://prove2.me/theorems/7feaf106-90cb-5791-9f5c-017a11eab031
-- title:
--   Three Flow Forty
-- statement:
--   Definitions and structural lemmas for Three Flow Forty, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
section Ends
variable {M : MG V E} {e : E} {a b x y : V}
end Ends
section liftPair
variable {M : MG V E} {u a b x y : V} {p q e : E}
end liftPair
namespace Inst
noncomputable def forty (I : Inst V E) (u : V) (p1 q1 : E) (b1 : V) (p2 q2 : E) (b2 : V) :
    Inst V E :=
  ⟨liftPair (liftPair I.M u p1 q1 b1) u p2 q2 b2, I.S.erase u, I.z, I.β, I.D⟩
structure FortyData (I : Inst V E) (u : V) (p1 q1 : E) (a1 b1 : V) (p2 q2 : E) (a2 b2 : V) :
    Prop where
  h1 : PairData I.M u p1 q1 a1 b1
  h2 : PairData (liftPair I.M u p1 q1 b1) u p2 q2 a2 b2
  hu : u ∈ I.W
  hb1 : b1 ∈ I.W
  hb2 : b2 ∈ I.W
  hcov : ∀ e ∈ I.M.cut {u}, e = p1 ∨ e = q1 ∨ e = p2 ∨ e = q2
section forty
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
namespace FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
end FortyData
end forty
end Inst
end ThreeFlow
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
noncomputable def other (M : MG V E) (u : V) (e : E) : V := if M.src e = u then M.tgt e else M.src e
namespace Inst
variable {I : Inst V E}
def NoLoop (I : Inst V E) : Prop := ∀ e ∈ I.M.act, I.M.src e ≠ I.M.tgt e
def NoDigon (I : Inst V E) : Prop :=
  ∀ e1 e2 : E, e1 ≠ e2 → ∀ u ∈ I.W, ∀ v ∈ I.W, u ≠ v → Ends I.M e1 u v → ¬ Ends I.M e2 u v
end Inst
end ThreeFlow


