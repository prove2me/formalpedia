-- Prove2me | Definitions.hex_fa.hex_19.Def_ThreeFlowLib_ThreeFlow
-- name    : ThreeFlowLib_ThreeFlow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T22:48:41.69966+00:00
-- url     : https://prove2.me/theorems/fa199107-2d45-5bce-a3cd-c06f9f833223
-- title:
--   Three Flow
-- statement:
--   Definitions and structural lemmas for Three Flow, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlow.lean

module
public import Mathlib
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Definitions.hex_2a.hex_8f.Def_ThreeFlowLib_ThreeFlowLTWZ
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm

set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
namespace ThreeFlow
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsNowhereZeroFlow (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (φ : G.Dart → ℤ) :
    Prop :=
  (∀ d, φ d.symm = -φ d) ∧ (∀ d, φ d ≠ 0 ∧ |φ d| < k) ∧
    ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0
end ThreeFlow


