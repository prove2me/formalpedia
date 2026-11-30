-- Prove2me | solution 1 for DirichletBridge.complexDomainL2_inner_re_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:03.836074+00:00
-- url     : https://prove2.me/submissions/29c6dd07-a1a7-4e3b-be69-a2af6bd1733f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_18.hex_d8.Thm_DirichletBridge_ofRealL2_inner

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
theorem _root_.solution (Ω : Set ℂ) (f g : ComplexDomainL2 Ω) :
    ⟪f, g⟫_ℂ =
      (⟪reL2 Ω f, reL2 Ω g⟫_ℝ + ⟪imL2 Ω f, imL2 Ω g⟫_ℝ : ℝ) +
        Complex.I * (⟪reL2 Ω f, imL2 Ω g⟫_ℝ - ⟪imL2 Ω f, reL2 Ω g⟫_ℝ : ℝ) := by
  calc
    ⟪f, g⟫_ℂ = ⟪ofRealL2 Ω (reL2 Ω f) + Complex.I • ofRealL2 Ω (imL2 Ω f),
        ofRealL2 Ω (reL2 Ω g) + Complex.I • ofRealL2 Ω (imL2 Ω g)⟫_ℂ := by
      rw [ofReal_reL2_add_I_imL2, ofReal_reL2_add_I_imL2]
    _ = _ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        ofRealL2_inner]
      apply Complex.ext <;> simp
      ring
end DirichletBridge
