-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:38.741351+00:00
-- url     : https://prove2.me/submissions/7d08e227-cca0-4f34-b18c-608264f8a2dd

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
theorem _root_.solution (Ω : Set ℂ) (u v : ComplexH01 Ω) :
    complexEnergyForm Ω u v = ∫ z in Ω,
      star (complexGradient Ω 0 u z) * complexGradient Ω 0 v z +
      star (complexGradient Ω 1 u z) * complexGradient Ω 1 v z := by
  have h0 := L2.integrable_inner (𝕜 := ℂ) (complexGradient Ω 0 u) (complexGradient Ω 0 v)
  have h1 := L2.integrable_inner (𝕜 := ℂ) (complexGradient Ω 1 u) (complexGradient Ω 1 v)
  rw [complexEnergyForm_apply, L2.inner_def, L2.inner_def, ← integral_add h0 h1]
  congr 1
  funext z
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
end DirichletBridge
