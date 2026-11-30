-- Prove2me | solution 1 for Auto.chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:13:22.264347+00:00
-- url     : https://prove2.me/submissions/2377e70f-a55b-472c-ae50-b3725da53cb2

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

theorem solution {x : ℝ} (hx : 1 / 2 ≤ x) : chi x = 1 := by
  unfold chi
  exact Real.smoothTransition.one_of_one_le (by linarith)
