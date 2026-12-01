-- Prove2me | Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
-- name    : ThreeFlowLib_ThreeFlowBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T21:59:31.988511+00:00
-- url     : https://prove2.me/theorems/5b3b74dc-11d9-5b94-a782-776439d3bfd0
-- title:
--   Three Flow Bridge
-- statement:
--   Definitions and structural lemmas for Three Flow Bridge, from Juan Pablo Traverso Gianini (jtraverso/three-flows; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nowhere-zero 3-flows in 6-edge-connected graphs (Lovasz-Thomassen-Wu-Zhang) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
namespace ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def fwd (d : G.Dart) : Prop := ((Fintype.equivFin V d.fst : ℕ) < Fintype.equivFin V d.snd)
noncomputable def toMG : MG (Option V) G.Dart where
  act := univ.filter (fwd G)
  src d := some d.fst
  tgt d := some d.snd
end ThreeFlow


