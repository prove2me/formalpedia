-- Prove2me | solution 1 for pinch_isSymmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:57.793592+00:00
-- url     : https://prove2.me/submissions/ff42f19e-5136-4e37-b0b0-294f24d0c929

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_60.hex_1c.Thm_blockProj_isSymmetric
public import Theorems.hex_7e.hex_0e.Thm_pinch_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution {D : F →ₗ[ℂ] F} (hD : D.IsSymmetric) : (pinch hT hn D).IsSymmetric := by
  intro x y
  simp only [pinch_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [blockProj_isSymmetric, hD, blockProj_isSymmetric]
