-- Prove2me | solution 1 for Formalism.LIFT.lift_LemmaU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:27:05.96131+00:00
-- url     : https://prove2.me/submissions/1a523494-e575-46cd-ae6f-425df68d0bbb

import Definitions.hex_35.hex_55.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_LagrangeIdeal
import Definitions.hex_14.hex_f9.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_LagrangeIdealCyc
import Definitions.hex_a7.hex_8b.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_Graded
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_c9.hex_bc.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UClaim
import Definitions.hex_8c.hex_f3.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UChase
import Definitions.hex_b5.hex_68.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CoeffSumXPowMulExpand
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Theorems.hex_26.hex_2f.Thm_Formalism_LIFT_gammaGradedStep_holds
import Theorems.hex_62.hex_73.Thm_Formalism_LIFT_lemmaU_of
import Theorems.hex_e9.hex_a7.Thm_Formalism_LIFT_uChase_proof
import Theorems.hex_1f.hex_2c.Thm_Formalism_LIFT_uClaim_of
import Theorems.hex_1c.hex_36.Thm_Formalism_LIFT_uGraded_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LIFT
namespace Formalism.LIFT
theorem _root_.solution : LemmaU := lemmaU_of (uClaim_of (uGraded_of gammaGradedStep_holds) gammaGradedStep_holds) uChase_proof
end Formalism.LIFT
