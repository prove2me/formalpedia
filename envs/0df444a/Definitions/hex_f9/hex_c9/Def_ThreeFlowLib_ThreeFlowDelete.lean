-- Prove2me | Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
-- name    : ThreeFlowLib_ThreeFlowDelete
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:06:58.38872+00:00
-- url     : https://prove2.me/theorems/f9c911bc-5f8d-574e-8aa5-1b06b0521986
-- title:
--   Three Flow Delete
-- statement:
--   Definitions and structural lemmas for Three Flow Delete, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
end Inst
noncomputable def delE (M : MG V E) (e : E) : MG V E := ⟨M.act.erase e, M.src, M.tgt⟩
namespace Inst
noncomputable def delete (I : Inst V E) (e : E) (s : ZMod 3) : Inst V E :=
  ⟨delE I.M e, I.S, I.z, fun v => I.β v - kappa I.M (fun _ => s) v e, I.D⟩
end Inst
end ThreeFlow
namespace ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace Inst
def NoTight (I : Inst V E) : Prop :=
  ∀ A ⊆ I.W, 2 ≤ A.card → A ≠ I.W → Roomy (I.d A) (I.bs A)
def IH (I : Inst V E) : Prop := ∀ J : Inst V E, J.Good → J.measure < I.measure → J.Solvable
end Inst
end ThreeFlow


