-- Prove2me | solution 2 for cos_le_cos_of_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:04.552628+00:00
-- url     : https://prove2.me/submissions/ac2bf7e3-f073-4914-92a3-2715fc10e747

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
theorem _root_.solution {δ y : ℝ} (hδ0 : 0 ≤ δ) (h1 : δ ≤ y) (h2 : y ≤ 2 * Real.pi - δ) :
    Real.cos y ≤ Real.cos δ := by
  rcases le_total y Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 h h1
  · have : Real.cos y = Real.cos (2 * Real.pi - y) := by rw [Real.cos_two_pi_sub]
    rw [this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)
