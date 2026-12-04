-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_weight_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:37.692154+00:00
-- url     : https://prove2.me/submissions/d990141c-4dc2-4a70-8723-49ab1298ec6e

import Definitions.hex_1e.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAtOfExists
import Definitions.hex_fc.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTypesAtOfWeight
import Definitions.hex_be.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAt
import Theorems.hex_35.hex_81.Thm_Formalism_FourierDecayAlt_P_PBI_exAt
import Theorems.hex_d7.hex_d0.Thm_Formalism_FourierDecayAlt_P_head_weight_at_of_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HeadWeightAt := by
  intro Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb ν'r m₀r hD hdd hF hcut hLev x hx γ₀ hγG hζ hγF
  exact head_weight_at_of_exists Wp Wq P p w X μ L st ν'r m₀r hD hcut hLev x hx γ₀ hγG hζ hγF
    (fun Ψ => PBI.exAt p hLev Ψ x hx hγG hζ hγF)
end Formalism.FourierDecayAlt.P
