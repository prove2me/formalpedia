-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_of_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:15:23.18199+00:00
-- url     : https://prove2.me/submissions/40d0d118-958d-4772-b524-a3b26a6d7c1b

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Theorems.hex_d8.hex_63.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeffIdentity_plainChart_of_three
import Theorems.hex_37.hex_00.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hA : GoodCurveClosed) (hB : OtherGroupCurvesClosed) (hC : MixedCoefficientClosed) (hD : BiadditiveOnColumns) : CoefficientIdentitySelfConjugate := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p _ H
  have := Y.algClosed
  have hb := Y.rawSelf_basic p
  exact SelfConjCharts.coeffIdentity_plainChart_of_three (Y.rawSelf p) V H (hA C V d _ _ _ hb H) (hB C V d _ _ _ hb H)
    (hC C V d _ _ _ hb (hD C V O dd Y d I0 p))
end Formalism.L2.FormalSeriesBounds
