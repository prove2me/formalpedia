-- Prove2me | solution 1 for DirichletBridge.compact_transfer_quartic_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:29.168133+00:00
-- url     : https://prove2.me/submissions/c038ac66-8e6a-467d-98e4-af168ccc1c35

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
omit [CompleteSpace W]
namespace DirichletBridge
theorem _root_.solution (J : V →L[ℝ] W) (T : W →L[ℝ] W)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v, ‖J v‖ ^ 4 ≤ C * (‖T (J v)‖ * ‖J v‖) * ‖v‖ ^ 2)
    (v : V) (hv : ‖v‖ ≤ 2) :
    ‖J v‖ ^ 4 ≤ (8 * (C + 1) * (‖J‖ + 1)) * ‖T (J v)‖ := by
  have hv2 : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
  have hJv : ‖J v‖ ≤ 2 * (‖J‖ + 1) := by
    calc ‖J v‖ ≤ ‖J‖ * ‖v‖ := J.le_opNorm v
      _ ≤ ‖J‖ * 2 := mul_le_mul_of_nonneg_left hv (norm_nonneg J)
      _ ≤ 2 * (‖J‖ + 1) := by linarith
  calc ‖J v‖ ^ 4 ≤ C * (‖T (J v)‖ * ‖J v‖) * ‖v‖ ^ 2 := hbound v
    _ ≤ C * (‖T (J v)‖ * (2 * (‖J‖ + 1))) * 4 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJv (norm_nonneg _)) hC)
        hv2 (sq_nonneg _) (by positivity)
    _ = (8 * C * (‖J‖ + 1)) * ‖T (J v)‖ := by ring
    _ ≤ (8 * (C + 1) * (‖J‖ + 1)) * ‖T (J v)‖ := by
      gcongr
      linarith
end DirichletBridge
