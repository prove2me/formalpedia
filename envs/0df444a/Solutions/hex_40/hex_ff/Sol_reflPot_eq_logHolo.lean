-- Prove2me | solution 1 for reflPot_eq_logHolo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:45.670053+00:00
-- url     : https://prove2.me/submissions/e8141f2b-39df-4bad-a26e-c363ab408865

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) : reflPot F = logHolo F (reflA ρ) 0 := by
  funext w
  unfold reflPot logHolo
  congr 1; funext η
  by_cases h : ‖η‖ ≤ ρ
  · simp only [reflA, h, if_true, sub_zero]
    rw [mul_comm]; congr 3; ring
  · simp [hf.supp η (not_le.1 h)]
