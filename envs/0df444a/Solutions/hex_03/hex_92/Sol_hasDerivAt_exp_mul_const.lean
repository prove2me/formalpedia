-- Prove2me | solution 1 for hasDerivAt_exp_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:28.951166+00:00
-- url     : https://prove2.me/submissions/dcb421a1-c973-44f8-ad68-a430c9d6960a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}
theorem _root_.solution (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cexp (θ * I) * c) (cexp (θ * I) * I * c) θ := by
  have := (((hasDerivAt_id θ).ofReal_comp).mul_const I).cexp.mul_const c
  simpa using this
