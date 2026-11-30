-- Prove2me | solution 2 for star_exp_neg_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:34.137817+00:00
-- url     : https://prove2.me/submissions/695c9972-69b3-42ab-b804-67a5b9df4b2d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution (β : ℝ) : star (exp (-(β * I))) * exp (-(β * I)) = 1 := by
  have : star (exp (-(β * I))) = exp (β * I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  rw [this, ← Complex.exp_add]; simp
