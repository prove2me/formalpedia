-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_self_eq_gradient_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:07.183767+00:00
-- url     : https://prove2.me/submissions/895dfef2-3521-4a51-99e2-e0ffcfe6fd2c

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : ComplexH01 Ω) :
    (complexEnergyForm Ω u u).re =
      ‖complexGradient Ω 0 u‖ ^ 2 + ‖complexGradient Ω 1 u‖ ^ 2 := by
  rw [complexEnergyForm_apply, Complex.add_re]
  change RCLike.re ⟪complexGradient Ω 0 u, complexGradient Ω 0 u⟫_ℂ +
    RCLike.re ⟪complexGradient Ω 1 u, complexGradient Ω 1 u⟫_ℂ = _
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq]
end DirichletBridge
