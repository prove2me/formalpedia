-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.thetaFrameAll_of_thetaFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:32:55.166977+00:00
-- url     : https://prove2.me/submissions/dadc61ad-00dc-430e-9827-201231757017

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_fa.hex_63.Thm_GlobalTheory_ThetaFrameCompare_FrameUniform_frameGiven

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
theorem _root_.solution (h : ThetaFrame) : ThetaFrameAll := by
  intro E _ _ _ H Dw l Xo c T io O _ β Y hP yt z hz _ G m
  exact FrameUniform.frameGiven (h E H Dw l Xo c O β Y hP T yt z _ ⟨hz, rfl⟩ G m)
end GlobalTheory.ThetaFrameCompare
