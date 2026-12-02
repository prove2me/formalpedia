-- Prove2me | solution 1 for Besicovitch.blueRootEdgeInternalSlack_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:36.58421+00:00
-- url     : https://prove2.me/submissions/e751e5b7-27fe-43a7-a9d9-e553a1a59c78

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_19.hex_3b.Thm_Besicovitch_blueRootEdge_internal_separator_lt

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
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖)
    (hmatching : 0 ≤ matchingFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
      ‖e - p₁ - w₁‖ ‖e - p₂ - w₂‖)
    (hendpoint : 0 ≤ blueEndpointFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
      ‖p₁‖ ‖p₂‖ ‖e - p₁ - w₁‖) :
    blueRootEdgeInternalSlack barC ‖p₁ - p₂‖ ‖w₂‖ ‖p₁‖ ‖p₂‖ < 0 := by
  have hseparator :=
    blueRootEdge_internal_separator_lt e p₁ p₂ w₁ w₂ he hp₁ hp₂ hw₁ hw₂
      hredSeparation hblueSeparation
  nlinarith
end Besicovitch
