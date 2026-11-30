-- Prove2me | solution 1 for DirichletBridge.ofRealL2_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:13.518135+00:00
-- url     : https://prove2.me/submissions/05f6f241-4d18-4330-9b8f-53ba140e5862

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_45.hex_ac.Thm_DirichletBridge_inner_domainL2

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (f g : DomainL2 Ω) :
    ⟪ofRealL2 Ω f, ofRealL2 Ω g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, inner_domainL2]
  calc
    (∫ z, ⟪ofRealL2 Ω f z, ofRealL2 Ω g z⟫_ℂ ∂(volume.restrict Ω)) =
        ∫ z, ((f z * g z : ℝ) : ℂ) ∂(volume.restrict Ω) := by
      apply integral_congr_ae
      filter_upwards [ofRealL2_coeFn Ω f, ofRealL2_coeFn Ω g] with z hf hg
      rw [hf, hg]
      simp [RCLike.inner_apply, mul_comm]
    _ = (∫ z, f z * g z ∂(volume.restrict Ω) : ℝ) := integral_complex_ofReal
end DirichletBridge
