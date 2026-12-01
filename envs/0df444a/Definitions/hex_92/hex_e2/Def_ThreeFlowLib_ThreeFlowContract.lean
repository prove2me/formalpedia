-- Prove2me | Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
-- name    : ThreeFlowLib_ThreeFlowContract
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:10:50.537975+00:00
-- url     : https://prove2.me/theorems/92e28571-249a-5c46-bd99-da837f3ae0f5
-- title:
--   Three Flow Contract
-- statement:
--   Definitions and structural lemmas for Three Flow Contract, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
def Inside (M : MG V E) (A : Finset V) (e : E) : Prop := M.src e ∈ A ∧ M.tgt e ∈ A
noncomputable def contrM (M : MG V E) (A : Finset V) (a : V) : MG V E :=
  ⟨M.act.filter (fun e => ¬ Inside M A e),
   fun e => if M.src e ∈ A then a else M.src e,
   fun e => if M.tgt e ∈ A then a else M.tgt e⟩
section contrM
variable (M : MG V E) {A : Finset V} {a : V}
noncomputable def expand (A : Finset V) (a : V) (B : Finset V) : Finset V :=
  if a ∈ B then B ∪ A else B
end contrM
end ThreeFlow
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
noncomputable def contrW (I : Inst V E) (A : Finset V) (a : V) : Inst V E :=
  ⟨contrM I.M A a, insert a (I.S \ A), I.z,
    fun v => if v = a then I.bs A else if v ∈ A then 0 else I.β v, I.D⟩
section contrW
variable {I : Inst V E} {A : Finset V} {a : V}
end contrW
end Inst
end ThreeFlow


