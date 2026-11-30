-- Prove2me | solution 1 for PalomarDirichlet.intervalIntegral_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:01.477034+00:00
-- url     : https://prove2.me/submissions/67fb6231-0be1-4ec9-ab39-c769fd441d18

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral]
  rw [integral_conj, integral_conj, map_sub]
