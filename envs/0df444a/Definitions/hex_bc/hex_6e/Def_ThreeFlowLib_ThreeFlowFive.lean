-- Prove2me | Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
-- name    : ThreeFlowLib_ThreeFlowFive
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:42:19.628669+00:00
-- url     : https://prove2.me/theorems/bc6e26e4-c527-5ecd-a2a3-901c4f4d5b2e
-- title:
--   Three Flow Five
-- statement:
--   Definitions and structural lemmas for Three Flow Five, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
def Fine (d : ℕ) (b : ZMod 3) : Prop := Roomy d b ∨ (d = 5 ∧ b = 1) ∨ (d = 6 ∧ b = -1)
def DangV (d : ℕ) (b : ZMod 3) : Prop := (d = 6 ∧ b = 0) ∨ (d = 7 ∧ b = -1)
variable {V E : Type*} [Fintype V]
namespace Inst
variable {I : Inst V E}
def Dang (I : Inst V E) (x : V) (B : Finset V) : Prop :=
  B ⊆ I.W.erase x ∧ B ≠ I.W.erase x ∧ DangV (I.d B) (I.bs B)
section five
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
end five
end Inst
end ThreeFlow


