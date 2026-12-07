-- Prove2me | Definitions.hex_ac.hex_02.Def_P07B_AffineProductIsAffine
-- name    : P07B_AffineProductIsAffine
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T16:35:36.040587+00:00
-- url     : https://prove2.me/theorems/ac028d3d-b5ad-59d1-b602-db8a7b5cd673
-- title:
--   Affine forms over the two-element field
-- statement:
--   Defines F₂ coefficient vectors, their explicit finite dot-product evaluation, affine forms with constant terms, the predicate of being an affine function, and the condition that two linear parts are dependent over F₂.
-- source:
--   Affine-gate criterion appearing in the restricted P07-B research analysis; this theorem concerns only finite-dimensional affine functions over F2.

import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace P07B

abbrev F2 := ZMod 2
abbrev Vector (n : ℕ) := Fin n → F2

def linearEval {n : ℕ} (a x : Vector n) : F2 :=
  ∑ i : Fin n, a i * x i

structure AffineForm (n : ℕ) where
  linear : Vector n
  constant : F2

def affineEval {n : ℕ} (f : AffineForm n) (x : Vector n) : F2 :=
  linearEval f.linear x + f.constant

def IsAffine {n : ℕ} (h : Vector n → F2) : Prop :=
  ∃ a : Vector n, ∃ c : F2, ∀ x, h x = linearEval a x + c

def LinearPartsRelated {n : ℕ} (a b : Vector n) : Prop :=
  a = 0 ∨ b = 0 ∨ a = b

end P07B


