-- Prove2me | solution 1 for Auto.Phi_eq_conePt
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:18:42.915671+00:00
-- url     : https://prove2.me/submissions/29ea362c-9a1b-43b0-ac36-eeaf4ac06ca7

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

theorem solution (r t u : ℝ) (hr : r ≠ 0) : Phi r t u = conePt r t (u / r) := by
  ext i
  fin_cases i <;> simp [Phi, conePt] <;> field_simp <;> ring
