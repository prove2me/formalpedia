-- Prove2me | solution 1 for DirichletBridge.norm_value_dilationH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:23.804023+00:00
-- url     : https://prove2.me/submissions/3a54f1f1-dafb-4cec-a5ef-5bc2c2bdca6e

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
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : H01 Ω) :
    ‖value Ω u‖ = R * ‖value unitDisk (dilationH01 Ω R hR hΩ u)‖ := by
  let S : Set (H01 Ω) := {v | ‖value Ω v‖ =
    R * ‖value unitDisk (dilationH01 Ω R hR hΩ v)‖}
  have hS : IsClosed S := isClosed_eq (value Ω).continuous.norm
    (continuous_const.mul ((value unitDisk).continuous.comp
      (dilationH01 Ω R hR hΩ).continuous).norm)
  have hcore : Set.range (coreToH01 Ω) ⊆ S := by
    rintro v ⟨w, rfl⟩
    change ‖value Ω (coreToH01 Ω w)‖ =
      R * ‖value unitDisk (dilationH01 Ω R hR hΩ (coreToH01 Ω w))‖
    rw [dilationH01_core, value_coreToH01]
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR.le (norm_nonneg _))).mp
    simpa only [mul_pow] using coreDilation_mass Ω R hR hΩ w
  exact closure_minimal hcore hS (coreToH01_dense Ω u)
end DirichletBridge
