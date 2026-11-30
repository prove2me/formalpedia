-- Prove2me | solution 1 for Formalism.MainNotions.J.theta_term_of_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:36.109132+00:00
-- url     : https://prove2.me/submissions/f0a71b8c-5bb8-4cc4-bf4b-326a09e56d0d

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
import Theorems.hex_24.hex_30.Thm_Formalism_MainNotions_J_genusOne_theta_norm_bound
import Theorems.hex_8e.hex_26.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_second_hypothesis_of_lifting
import Theorems.hex_67.hex_d8.Thm_Formalism_MainNotions_flipTwoThree_second_hypothesis_of_lifting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Cn C cL : ℝ) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D)
    (hth : Formalism.MainNotions.TaylorLogMetric.th22 D T C e) (hfree : Formalism.MainNotions.GlobalTheoryTheory.ThFree D) (hl : Formalism.MainNotions.GlobalTheoryTheory.ThLinkLe D T e)
    (hN : NumsL D large₂ Cn cL) : Formalism.MainNotions.placeRankTwoOne.GenusOneThetaNorm D large₂ (C * (1 + Cn) * cL) :=
  genusOne_theta_norm_bound D large₂ Cn (C * (1 + Cn)) cL (flipTwoThree.second_hypothesis_of_lifting D Cn C large₂.sc.x T e hth hfree hl) hN
end Formalism.MainNotions.J
