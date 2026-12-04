-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStdD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:41.416565+00:00
-- url     : https://prove2.me/submissions/780db4ef-536e-4938-9cbd-4db4473b5dda

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_8d.hex_d2.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_toStd_blocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) {g : ℝ} (hg : 0 < g) (b : ℕ) (P : C.LPt) (i : ℕ) :
    D.IsLocPt (D.toStd r g b P) i ↔ D.IsLocPt P i := by
  unfold D.IsLocPt
  rw [toStd_blocks r hg b P, ptSize_toStd]
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
