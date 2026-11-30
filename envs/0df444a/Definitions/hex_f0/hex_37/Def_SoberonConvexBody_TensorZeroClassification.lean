-- Prove2me | Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
-- name    : SoberonConvexBody_TensorZeroClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:34:01.069184+00:00
-- url     : https://prove2.me/theorems/f037843f-61ee-4771-9cee-cd8223b1b6b7
-- title:
--   Tensor Zero Classification
-- statement:
--   Definitions and structural lemmas for Tensor Zero Classification, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def reframe (p : Equiv.Perm (Fin 4)) (s : Fin 4 -> Real)
    (q : Fin 4 -> E4) : Fin 4 -> E4 := fun i => s i • q (p i)
end SoberonConvexBody.Tensors


