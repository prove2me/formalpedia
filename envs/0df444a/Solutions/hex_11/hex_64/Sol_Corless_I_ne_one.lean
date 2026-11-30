-- Prove2me | solution 1 for Corless.I_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T22:41:58.758349+00:00
-- url     : https://prove2.me/submissions/00a8d3cf-9a21-44ce-a6de-4e7a76a39400

module
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Definitions.hex_cf.hex_7d.Def_LeanPool_CorlessNilpotent_Main
public import Definitions.hex_fb.hex_cc.Def_LeanPool_CorlessNilpotent_Matrix
public import Theorems.hex_ac.hex_3e.Thm_Corless_Dv_one
public import Theorems.hex_d0.hex_c0.Thm_Corless_Dv_zero
attribute [local simp] Corless.Dv_one
attribute [local simp] Corless.Dv_zero



set_option autoImplicit true
@[expose] public section
public section
open Polynomial Matrix
open Corless
namespace Corless
theorem _root_.solution : Complex.I ≠ 1 := fun h => by
  have := congrArg Complex.re h
  simp at this
end Corless
