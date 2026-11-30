-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.exists_priceBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:18.383134+00:00
-- url     : https://prove2.me/submissions/2aface10-0f7a-453f-b7df-5a3e75991ce2

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_d1.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_threshold_ge_nine
import Theorems.hex_06.hex_b9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_priceThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : ∃ C₀ : ℝ, 9 ≤ C₀ ∧ PriceBound C₀ :=
  ⟨priceThreshold, price_threshold_ge_nine, ne_priceThreshold⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
