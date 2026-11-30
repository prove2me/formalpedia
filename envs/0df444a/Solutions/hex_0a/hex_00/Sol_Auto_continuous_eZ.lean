-- Prove2me | solution 1 for Auto.continuous_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:57.054717+00:00
-- url     : https://prove2.me/submissions/3a592a47-c05e-412e-bd09-9f0af9e0786d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (k : ℤ) : Continuous (eZ k) :=
  by unfold eZ e; fun_prop
end Auto
