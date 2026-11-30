-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.LIFTV.lagrangeIdealSg_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:23.839056+00:00
-- url     : https://prove2.me/submissions/316c0565-f1aa-49ef-b552-f72b1ad0508a

import Definitions.hex_ff.hex_03.Def_Formalism_EisensteinCokernelLengths_StatementLIFTV
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Theorems.hex_ac.hex_19.Thm_Formalism_LIFT_lift_LagrangeIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.LIFTV
namespace Formalism.ZetaNonvanishing.LIFTV
theorem _root_.solution : LagrangeIdealSg := by
  intro ℓ _ R _ _ sg S₁ S₂ c hd hc
  exact Formalism.LIFT.lift_LagrangeIdeal R (ℓ : R) ℤ S₁ S₂ c (fun a b => sg + padicValInt ℓ (a - b)) hd hc
end Formalism.ZetaNonvanishing.LIFTV
