-- Prove2me | Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
-- name    : SoberonConvexBody_TensorZeroAlgebra
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:54:24.863613+00:00
-- url     : https://prove2.me/theorems/b2ee75bd-cf80-49bd-a418-e81e9f29f4b9
-- title:
--   Tensor Zero Algebra
-- statement:
--   Definitions and structural lemmas for Tensor Zero Algebra, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
def mOperator (x : E4) : E4 :=
  WithLp.toLp 2 ![x 1 + x 2 + x 3, x 0 + x 1,
    x 0 + 2 * x 2, x 0 + 4 * x 3]
end SoberonConvexBody.Tensors


