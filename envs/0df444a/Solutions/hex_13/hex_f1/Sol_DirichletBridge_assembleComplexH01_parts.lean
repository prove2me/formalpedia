-- Prove2me | solution 1 for DirichletBridge.assembleComplexH01_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:42.302132+00:00
-- url     : https://prove2.me/submissions/3d317162-be1c-404a-93f0-04c274f8a632

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7f.hex_2c.Thm_DirichletBridge_complexDomainJet_ext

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
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (x : ComplexH01 Ω) :
    assembleComplexH01 Ω (realH01Part Ω hΩ x) (imagH01Part Ω hΩ x) = x := by
  apply Subtype.ext
  apply complexDomainJet_ext Ω
  · simp only [assembleComplexH01, map_add, realJetPart_ofRealJet,
      realJetPart_I_smul, imagJetPart_ofRealJet, neg_zero, add_zero,
      realDomainJet_realH01Part]
  · simp only [assembleComplexH01, map_add, imagJetPart_ofRealJet,
      imagJetPart_I_smul, realJetPart_ofRealJet, zero_add,
      realDomainJet_imagH01Part]
end DirichletBridge
