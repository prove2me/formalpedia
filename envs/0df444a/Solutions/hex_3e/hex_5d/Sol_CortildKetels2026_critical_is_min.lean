-- Prove2me | solution 1 for CortildKetels2026.critical_is_min
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:32:04.714488+00:00
-- url     : https://prove2.me/submissions/72613876-87cb-4c71-a82e-d23e6535a580

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem critical_is_min_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hPL : PLIneq μ f) (x : E) (hx : ∇ f x = 0) :
    ∀ y, f x ≤ f y := by
  intro y
  have _hμ := hμ
  have h1 := hPL.2 x
  rw [hx, norm_zero] at h1
  have h2 : (⨅ z, f z) ≤ f y := ciInf_le hPL.1 y
  have h3 : (0 : ℝ) ^ 2 / (2 * μ) = 0 := by simp
  linarith

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hPL : PLIneq μ f) (x : E) (hx : ∇ f x = 0) :
    ∀ y, f x ≤ f y := by
  apply CortildKetels2026.critical_is_min_arch <;> assumption
