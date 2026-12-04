-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.fibreGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:49:31.329577+00:00
-- url     : https://prove2.me/submissions/1747330c-9f5c-4449-b572-cdfe03b6f99a

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_5a.hex_2c.Thm_Formalism_L2_Pj_gfp_gen
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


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
theorem _root_.solution : FibreGenerator :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ => Formalism.L2.Pj.gfp_gen GlobalTheory.abelianSchemeLaws_all.2.secTwist x
end GlobalTheory.ThetaFrameCompare
