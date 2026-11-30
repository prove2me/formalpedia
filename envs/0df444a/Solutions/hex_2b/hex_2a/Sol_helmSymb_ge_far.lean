-- Prove2me | solution 1 for helmSymb_ge_far
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:26.652289+00:00
-- url     : https://prove2.me/submissions/af375d63-3c99-4af6-9685-68350124e4d4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {ξ : ℂ} (h : k / π ≤ ‖ξ‖) :
    3 * π ^ 2 * ‖ξ‖ ^ 2 ≤ helmSymb k ξ := by
  have hp := Real.pi_pos
  have : k ≤ π * ‖ξ‖ := by rwa [div_le_iff₀ hp, mul_comm] at h
  unfold helmSymb
  nlinarith
