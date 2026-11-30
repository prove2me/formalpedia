-- Prove2me | solution 1 for Auto.intervalIntegrable_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:53.337365+00:00
-- url     : https://prove2.me/submissions/851812c7-4f34-4b1a-bd04-c543e7b3c5d8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (k : ℤ) (a b : ℝ) :
    IntervalIntegrable (eZ k) volume a b :=
  (continuous_eZ k).intervalIntegrable _ _
end Auto
