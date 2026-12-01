-- Prove2me | Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
-- name    : ThreeFlowLib_ThreeFlowDefs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T21:59:07.32067+00:00
-- url     : https://prove2.me/theorems/a145491a-b6e9-5885-9967-c3fb4624cc39
-- title:
--   Three Flow Defs
-- statement:
--   Definitions and structural lemmas for Three Flow Defs, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDefs.lean

module
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
def CutOK (d : ℕ) (b : ZMod 3) : Prop := 6 ≤ d ∨ (d = 5 ∧ b ≠ 0) ∨ (d = 4 ∧ b = 0)
def RootOK (d : ℕ) (b : ZMod 3) : Prop := d ≤ 5 ∨ (d = 6 ∧ b ≠ 0) ∨ (d = 7 ∧ b = 0)
def LTWZ (V E : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (M : MG V E) (β : V → ZMod 3) (z : V) (D : E → ZMod 3),
    ∑ v, β v = 0 →
    (∀ e ∈ M.cut {z}, D e ≠ 0) →
    M.bd D z = β z →
    RootOK (M.cut {z}).card (β z) →
    (∀ A : Finset V, z ∉ A → A.Nonempty → insert z A ≠ univ →
      CutOK (M.cut A).card (∑ v ∈ A, β v)) →
    ∃ f : E → ZMod 3, (∀ e ∈ M.act, f e ≠ 0) ∧ (∀ e ∈ M.cut {z}, f e = D e) ∧ M.bd f = β
end ThreeFlow


