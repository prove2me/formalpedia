-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_of_four_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:16.595202+00:00
-- url     : https://prove2.me/submissions/7297498f-b3ac-4c3d-9a91-ac6cc297de63

import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
import Definitions.hex_69.hex_6b.Def_Formalism_LocalToGlobal_CharacterGerms_FrobPowSmul
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
import Theorems.hex_ee.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_r1sFrob_holds
import Theorems.hex_fe.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_r1sRoots_holds
import Theorems.hex_3c.hex_f2.Thm_Formalism_L2_FormalSeriesBounds_biadditive_on_columns
import Theorems.hex_04.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_coeffIdentity_selfConj_of_four
import Theorems.hex_26.hex_36.Thm_Formalism_L2_FormalSeriesBounds_good_curve_closed
import Theorems.hex_61.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_r1sExpLow_holds
import Theorems.hex_04.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_r1sRestB_holds
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_r1sRestC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hHL : GaugeLeadingTermLinear) (hHR : GaugeRescalingSymmetry) (hHI : IntegralUnitFamilies) (hGe : GenericPointUnitCongruence) : CoefficientIdentitySelfConjugate :=
  coeffIdentity_selfConj_of_four good_curve_closed r1sRestB_holds
    (r1sRestC_of r1sFrob_holds r1sRoots_holds r1sExpLow_holds hHL hHR hHI hGe) biadditive_on_columns
end Formalism.L2.FormalSeriesBounds
