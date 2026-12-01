-- Prove2me | Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
-- name    : ThreeFlowLib_ThreeFlowInst
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:00:11.786695+00:00
-- url     : https://prove2.me/theorems/cbe26c6b-1290-56ea-9f35-c9963594feb4
-- title:
--   Three Flow Inst
-- statement:
--   Definitions and structural lemmas for Three Flow Inst, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
def Roomy (d : ℕ) (b : ZMod 3) : Prop := 8 ≤ d ∨ (d = 6 ∧ b = 0) ∨ (d = 7 ∧ b ≠ 0)
def Deficient (d : ℕ) (b : ZMod 3) : Prop := d ≤ 4 ∨ (d = 5 ∧ b = 0)
structure Inst (V E : Type*) where
  /-- The multigraph. -/
  M : MG V E
  /-- The live vertices. -/
  S : Finset V
  /-- The root. -/
  z : V
  /-- The boundary. -/
  β : V → ZMod 3
  /-- The pre-orientation of the root edges. -/
  D : E → ZMod 3
namespace Inst
variable {V E : Type*} [Fintype V]
noncomputable def W (I : Inst V E) : Finset V := I.S.erase I.z
noncomputable def d (I : Inst V E) (A : Finset V) : ℕ := (I.M.cut A).card
noncomputable def bs (I : Inst V E) (A : Finset V) : ZMod 3 := ∑ v ∈ A, I.β v
structure Good (I : Inst V E) : Prop where
  z_mem : I.z ∈ I.S
  ends : ∀ e ∈ I.M.act, I.M.src e ∈ I.S ∧ I.M.tgt e ∈ I.S
  β_out : ∀ v, v ∉ I.S → I.β v = 0
  sum_β : ∑ v, I.β v = 0
  D_ne : ∀ e ∈ I.M.cut {I.z}, I.D e ≠ 0
  D_bd : I.M.bd I.D I.z = I.β I.z
  root : RootOK (I.d {I.z}) (I.β I.z)
  cuts : ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W → CutOK (I.d A) (I.bs A)
structure Pre (I : Inst V E) : Prop where
  z_mem : I.z ∈ I.S
  ends : ∀ e ∈ I.M.act, I.M.src e ∈ I.S ∧ I.M.tgt e ∈ I.S
  β_out : ∀ v, v ∉ I.S → I.β v = 0
  sum_β : ∑ v, I.β v = 0
  D_ne : ∀ e ∈ I.M.cut {I.z}, I.D e ≠ 0
  D_bd : I.M.bd I.D I.z = I.β I.z
def Solvable (I : Inst V E) : Prop :=
  ∃ f : E → ZMod 3, (∀ e ∈ I.M.act, f e ≠ 0) ∧ (∀ e ∈ I.M.cut {I.z}, f e = I.D e) ∧
    I.M.bd f = I.β
def Solvable' (I : Inst V E) (f : E → ZMod 3) : Prop :=
  (∀ e ∈ I.M.act, f e ≠ 0) ∧ (∀ e ∈ I.M.cut {I.z}, f e = I.D e) ∧ I.M.bd f = I.β
noncomputable def measure (I : Inst V E) : ℕ :=
  8 * (I.S.card + I.M.act.card) + (7 - I.d {I.z})
end Inst
end ThreeFlow


