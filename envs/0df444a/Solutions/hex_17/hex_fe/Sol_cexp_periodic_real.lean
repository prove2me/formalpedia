-- Prove2me | solution 1 for cexp_periodic_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:33.304174+00:00
-- url     : https://prove2.me/submissions/acf05278-355a-4abc-871b-2fe8c2ae7b93

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (θ : ℝ) : cexp (((θ + 2 * π : ℝ) : ℂ) * I) = cexp (θ * I) := by
  have := Complex.exp_mul_I_periodic (θ : ℂ)
  push_cast
  exact this
