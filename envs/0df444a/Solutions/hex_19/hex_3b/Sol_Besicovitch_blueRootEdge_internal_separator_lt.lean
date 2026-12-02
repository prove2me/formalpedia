-- Prove2me | solution 1 for Besicovitch.blueRootEdge_internal_separator_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:11.139991+00:00
-- url     : https://prove2.me/submissions/2f0ac95e-f9a3-4859-bde6-81838f669ad0

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_5c.hex_e4.Thm_Besicovitch_rootEdge_internal_separator_lt
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1)
    (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1)
    (hredSeparation : barC ≤ ‖p₁ - p₂‖)
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖) :
    19 * matchingFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖e - p₁ - w₁‖ ‖e - p₂ - w₂‖ +
        6 * blueEndpointFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖p₁‖ ‖p₂‖ ‖e - p₁ - w₁‖ +
        24 * blueRootEdgeInternalSlack barC ‖p₁ - p₂‖ ‖w₂‖ ‖p₁‖ ‖p₂‖ <
      0 := by
  have hseparator := rootEdge_internal_separator_lt e w₁ w₂ p₁ p₂ he hw₁ hw₂ hp₁ hp₂
    hblueSeparation hredSeparation
  have hcross₁ : e - w₁ - p₁ = e - p₁ - w₁ := by abel
  have hcross₂ : e - w₂ - p₂ = e - p₂ - w₂ := by abel
  rw [hcross₁, hcross₂] at hseparator
  simp only [matchingFailureSlack, redEndpointFailureSlack, redRootEdgeInternalSlack,
    blueEndpointFailureSlack, blueRootEdgeInternalSlack] at hseparator ⊢
  nlinarith
end Besicovitch
