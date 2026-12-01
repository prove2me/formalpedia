-- Prove2me | Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
-- name    : ThreeFlowLib_SixFlowTutte
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T21:53:30.314008+00:00
-- url     : https://prove2.me/theorems/3743406c-d65c-5925-8fb0-160950fcdcac
-- title:
--   Six Flow Tutte
-- statement:
--   Definitions and structural lemmas for Six Flow Tutte, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
namespace SixFlow
namespace Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def ex (ψ : G.Dart → ℤ) (v : V) : ℤ := ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), ψ d
def Good (k : ℕ) (φ : G.Dart → ZMod k) (ψ : G.Dart → ℤ) : Prop :=
  (∀ d, ψ d.symm = -ψ d) ∧ (∀ d, (ψ d : ZMod k) = φ d) ∧ ∀ d, |ψ d| < k
noncomputable def pot (ψ : G.Dart → ℤ) : ℕ := ∑ v, (ex ψ v).natAbs
end Tutte
end SixFlow


