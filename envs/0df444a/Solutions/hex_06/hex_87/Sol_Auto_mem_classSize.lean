-- Prove2me | solution 1 for Auto.mem_classSize
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:13:26.290839+00:00
-- url     : https://prove2.me/submissions/5396beba-7e12-4383-9a8e-0097d45282d0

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

theorem solution {N r m : ℕ} (_hr : r < 11) :
    m < classSize N r ↔ r + 11 * m < N := by
  unfold classSize
  omega
