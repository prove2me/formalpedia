-- Prove2me | solution 1 for le_sqrt_of_pow_four_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:07.795508+00:00
-- url     : https://prove2.me/submissions/33531c28-4063-4006-a180-79673dd75acf

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem solution {a c : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ a ^ 2 * c) :
    a ≤ Real.sqrt c := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0; exact Real.sqrt_nonneg _
  · have hp2 : 0 < a ^ 2 := by positivity
    have h2 : a ^ 2 ≤ c := by nlinarith
    calc a = |a| := (abs_of_nonneg ha).symm
      _ ≤ Real.sqrt c := Real.abs_le_sqrt h2
