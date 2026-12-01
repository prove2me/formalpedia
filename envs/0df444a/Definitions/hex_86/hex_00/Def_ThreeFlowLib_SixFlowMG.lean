-- Prove2me | Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
-- name    : ThreeFlowLib_SixFlowMG
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T21:56:32.992505+00:00
-- url     : https://prove2.me/theorems/8600f155-17e1-58c9-8966-17e249a4b942
-- title:
--   Six Flow MG
-- statement:
--   Definitions and structural lemmas for Six Flow MG, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
namespace SixFlow
structure MG (V E : Type*) where
  /-- The active edges. -/
  act : Finset E
  /-- The tail of an edge. -/
  src : E → V
  /-- The head of an edge. -/
  tgt : E → V
namespace MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
noncomputable def bd (f : E → A) (v : V) : A :=
  ∑ e ∈ M.act, ((if M.tgt e = v then f e else 0) - (if M.src e = v then f e else 0))
noncomputable def ins (T : Finset V) : Finset E :=
  M.act.filter fun e => M.src e ∈ T ∧ M.tgt e ∈ T
noncomputable def cut (S : Finset V) : Finset E :=
  M.act.filter fun e => (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.src e ∉ S ∧ M.tgt e ∈ S)
noncomputable def ind (F : Finset E) (a : A) : E → A := fun e => if e ∈ F then a else 0
def Ev (F : Finset E) : Prop := M.bd (ind F (1 : ZMod 2)) = 0
def shadow (Q : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {z | ∃ e ∈ Q, s(M.src e, M.tgt e) = z}
def Conn (Q : Finset E) (W : Finset V) : Prop :=
  Q ⊆ M.ins W ∧ ∀ a ∈ W, ∀ b ∈ W, (M.shadow Q).Reachable a b
variable {M}
end MG
end SixFlow


