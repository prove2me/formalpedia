-- Prove2me | Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
-- name    : SoberonConvexBody_TensorLocal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:31:58.320742+00:00
-- url     : https://prove2.me/theorems/df650455-72f2-5420-9123-cf203ea6077e
-- title:
--   Tensor Local
-- statement:
--   Definitions and structural lemmas for Tensor Local, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
open Set
def coordinateVector (i : Fin 4) : E4 :=
  EuclideanSpace.single i 1
def standardFrame : Fin 4 -> E4 := coordinateVector
def localB (q : Fin 4 -> E4) (i : Fin 4) : Real := mForm (q 0) (q i)
def localD (q : Fin 4 -> E4) : Real :=
  q 0 0 * C (q 1) (q 2) (q 3) -
    q 1 0 * C (q 0) (q 2) (q 3) -
    q 2 0 * C (q 0) (q 1) (q 3) -
    q 3 0 * C (q 0) (q 1) (q 2)
def localE (q : Fin 4 -> E4) : Real :=
  (localB q 1 + q 0 0 * q 1 0) * C (q 0) (q 2) (q 3) +
  (localB q 2 + q 0 0 * q 2 0) * C (q 0) (q 1) (q 3) +
  (localB q 3 + q 0 0 * q 3 0) * C (q 0) (q 1) (q 2)
def localV1 (q : Fin 4 -> E4) : Real :=
  1 - localB q 2 * localB q 3 + (3 / 2 : Real) * (q 0 0)^2 * q 2 0 * q 3 0
def localV2 (q : Fin 4 -> E4) : Real := 1 - localB q 1 * localB q 3
def localV3 (q : Fin 4 -> E4) : Real := 1 - localB q 1 * localB q 2
def localW (q : Fin 4 -> E4) : Real :=
  (3 / 4 : Real) * q 0 0 * localD q + (3 / 2 : Real) * localE q
def tensorIdentityNeighborhood : Set (Fin 4 -> E4) :=
  {q | (1 / 2 : Real) < localD q ∧
    |localB q 1 - 1| < (1 / 16 : Real) ∧
    |localB q 2 - 1| < (1 / 16 : Real) ∧
    |localB q 3 - 1| < (1 / 16 : Real) ∧
    (localV1 q)^2 < (1 / 64 : Real) ∧
    (localV2 q)^2 < (1 / 64 : Real) ∧
    (localV3 q)^2 < (1 / 64 : Real) ∧
    (localW q)^2 < 1}

 set_option maxHeartbeats 1000000
end SoberonConvexBody.Tensors


