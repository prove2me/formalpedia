-- Prove2me | solution 1 for inner_projE0_self
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:26.096774+00:00
-- url     : https://prove2.me/submissions/c077ddf5-b8da-4f4e-863f-f27d02b820b6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)

theorem solution (x : L2N) : ⟪x, projE0 x⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
  simp [projE0, e0, lp.inner_single_left, lp.inner_single_right, inner_smul_right, Complex.mul_conj, Complex.normSq_eq_norm_sq]
