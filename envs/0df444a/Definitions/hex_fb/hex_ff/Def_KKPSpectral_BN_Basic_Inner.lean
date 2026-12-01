-- Prove2me | Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
-- name    : KKPSpectral_BN_Basic_Inner
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:47:05.354278+00:00
-- url     : https://prove2.me/theorems/fbff7389-2198-5a2d-bf40-0f4b2a8b5717
-- title:
--   Inner
-- statement:
--   Definitions and structural lemmas for Inner, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace BN
open Matrix
open scoped Matrix
variable {m n : Type*}
def inner [Fintype n] (B C : Matrix n n ℝ) : ℝ :=
  (Bᵀ * C).trace
section Inner
variable [Fintype n]
end Inner
def posPart (X : Matrix m n ℝ) : Matrix m n ℝ :=
  of fun i j => max (X i j) 0
def e [DecidableEq n] (k : n) : n → ℝ :=
  Pi.single k 1
end BN


