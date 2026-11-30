-- Prove2me | Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
-- name    : SoberonConvexBody_TensorDefs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:53:49.711584+00:00
-- url     : https://prove2.me/theorems/79696b45-5bb4-49a5-9270-a13586000d87
-- title:
--   Tensor Defs
-- statement:
--   Definitions and structural lemmas for Tensor Defs, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean

import Mathlib
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
namespace Tensors
open scoped BigOperators
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)
def mForm (x y : E4) : ℝ :=
  x₀(x) * (x₁(y) + x₂(y) + x₃(y)) +
  x₁(x) * (x₀(y) + x₁(y)) +
  x₂(x) * (x₀(y) + 2 * x₂(y)) +
  x₃(x) * (x₀(y) + 4 * x₃(y))
def nForm (x y : E4) : ℝ := mForm x y + x₀(x) * x₀(y)
def A0 (x y z : E4) : ℝ :=
  (x₀(x) * mForm y z + x₀(y) * mForm x z + x₀(z) * mForm x y) / 3
def C (x y z : E4) : ℝ :=
    x₁(x) * x₂(y) * x₃(z) + x₁(x) * x₃(y) * x₂(z)
  + x₂(x) * x₁(y) * x₃(z) + x₂(x) * x₃(y) * x₁(z)
  + x₃(x) * x₁(y) * x₂(z) + x₃(x) * x₂(y) * x₁(z)
def B (w x y z : E4) : ℝ :=
  (nForm w x * nForm y z + nForm w y * nForm x z +
    nForm w z * nForm x y) / 3
def A (tau : ℝ) (x y z : E4) : ℝ := A0 x y z + tau * C x y z
def IsONFrame (q : Fin 4 → E4) : Prop :=
  ∀ i j, inner ℝ (q i) (q j) = if i = j then 1 else 0
def obstruction (tau : ℝ) (q : Fin 4 → E4) : E5 :=
  WithLp.toLp 2 ![A tau (q 1) (q 2) (q 3),
    A tau (q 0) (q 2) (q 3),
    A tau (q 0) (q 1) (q 3),
    A tau (q 0) (q 1) (q 2),
    B (q 0) (q 1) (q 2) (q 3)]
end Tensors
end SoberonConvexBody


