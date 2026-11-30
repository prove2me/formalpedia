-- Prove2me | solution 1 for DirichletTransform.TwoVariable.pair_comp_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:31.750477+00:00
-- url     : https://prove2.me/submissions/ec5bfed8-786a-4dad-ab6f-14208370be93

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Matrix
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (x y : ℂ) : pair x y ∘ swap = pair y x := by
  funext i
  fin_cases i <;> rfl
end DirichletTransform.TwoVariable
