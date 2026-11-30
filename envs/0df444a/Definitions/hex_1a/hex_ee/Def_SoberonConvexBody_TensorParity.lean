-- Prove2me | Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
-- name    : SoberonConvexBody_TensorParity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:58:56.205662+00:00
-- url     : https://prove2.me/theorems/1aee1e25-eeac-53c9-893c-9d15766b9b2f
-- title:
--   Tensor Parity
-- statement:
--   Definitions and structural lemmas for Tensor Parity, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorParity.lean

import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def twoSigns (f : Real -> Real) : Real := f 1 + f (-1)
def signAverage4 (f : Real -> Real -> Real -> Real -> Real) : Real :=
  (1 / 16 : Real) * twoSigns (fun a => twoSigns (fun b =>
    twoSigns (fun c => twoSigns (fun d => f a b c d))))
def linearCombination4 (q : Fin 4 -> E4) (a b c d : Real) : E4 :=
  a • q 0 + b • q 1 + c • q 2 + d • q 3
def tensorPolynomial (tau : Real) (x : E4) : Real :=
  A tau x x x + B x x x x
end SoberonConvexBody.Tensors


