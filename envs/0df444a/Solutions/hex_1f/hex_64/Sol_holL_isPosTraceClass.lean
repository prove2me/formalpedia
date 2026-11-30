-- Prove2me | solution 1 for holL_isPosTraceClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:59.10031+00:00
-- url     : https://prove2.me/submissions/39fe5a94-ee39-47f7-8784-02b4daad1c68

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_ea.Thm_posTrace_holL
public import Theorems.hex_91.hex_e7.Thm_holL_isPositive

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : IsPosTraceClass (holL G k r) := by
  refine ⟨holL_isPositive k hG hr, ?_⟩
  rw [posTrace_holL k hG hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
