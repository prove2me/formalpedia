-- Prove2me | solution 1 for cos_le_cos_of_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:34:12.177448+00:00
-- url     : https://prove2.me/submissions/57c4d16f-1aaf-4921-9f41-a936089ab6b7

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

theorem solution {δ y : ℝ} (hδ0 : 0 ≤ δ) (h1 : δ ≤ y) (h2 : y ≤ 2 * Real.pi - δ) :
    Real.cos y ≤ Real.cos δ := by
  rcases le_or_gt y Real.pi with hy | hy
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hy h1
  · rw [← Real.cos_two_pi_sub y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)
