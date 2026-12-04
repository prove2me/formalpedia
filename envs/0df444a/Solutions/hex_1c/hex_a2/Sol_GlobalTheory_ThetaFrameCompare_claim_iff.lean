-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.claim_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:52:45.76003+00:00
-- url     : https://prove2.me/submissions/02496664-1e54-40bd-8ab0-c8883a213bd6

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_9e.hex_11.Thm_GlobalTheory_ThetaFrameCompare_genericFibre_iff
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_ThetaFrameCompare_thetaFrame_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution : Claim ↔ (ThetaFrameAll ∧ GenFibreAll) ∧ FibreGenerator := by
  refine ⟨fun ⟨h, hG⟩ => ?_, fun ⟨⟨h, hG⟩, h₀⟩ => ⟨(thetaFrame_iff hG).2 ⟨h, h₀⟩, genericFibre_iff.2 hG⟩⟩
  have hG' := genericFibre_iff.1 hG
  exact ⟨⟨((thetaFrame_iff hG').1 h).1, hG'⟩, ((thetaFrame_iff hG').1 h).2⟩
end GlobalTheory.ThetaFrameCompare
