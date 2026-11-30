-- Prove2me | solution 2 for le_sqrt_of_pow_four_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:11.777708+00:00
-- url     : https://prove2.me/submissions/9e6f38db-9952-4bf4-8182-17d7107fe878

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {a c : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ a ^ 2 * c) :
    a ≤ Real.sqrt c := by
  rcases ha.lt_or_eq with ha | rfl
  · have h2 : a ^ 2 ≤ c := by
      have : a ^ 2 * a ^ 2 ≤ a ^ 2 * c := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt h2
  · exact Real.sqrt_nonneg _
