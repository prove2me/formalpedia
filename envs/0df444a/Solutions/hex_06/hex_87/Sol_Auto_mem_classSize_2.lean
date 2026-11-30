-- Prove2me | solution 2 for Auto.mem_classSize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:58:44.494653+00:00
-- url     : https://prove2.me/submissions/52051f0d-c5dc-42e4-993e-9cd58752b980

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N r m : ℕ} (_hr : r < 11) :
    m < classSize N r ↔ r + 11 * m < N := by
  rw [classSize]
  omega
end Auto
