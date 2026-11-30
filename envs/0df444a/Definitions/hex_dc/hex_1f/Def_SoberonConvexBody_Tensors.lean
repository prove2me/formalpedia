-- Prove2me | Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
-- name    : SoberonConvexBody_Tensors
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:35:41.339937+00:00
-- url     : https://prove2.me/theorems/dc1ffd40-6e76-5193-b348-9d08b4a16d70
-- title:
--   Tensors
-- statement:
--   Definitions and structural lemmas for Tensors, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
open Set
def tensorZeroNeighborhood : Set (Fin 4 -> E4) :=
  ⋃ p : Equiv.Perm (Fin 4), ⋃ s : Fin 4 -> Real,
    (reframe p s) ⁻¹' tensorIdentityNeighborhood
def tensorPerturbation (q : Fin 4 -> E4) : E5 := obstruction 1 q - obstruction 0 q
end SoberonConvexBody.Tensors


