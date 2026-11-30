-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.priceBoundLargePrimes_priceThreshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:42:06.032703+00:00
-- url     : https://prove2.me/submissions/775b5a16-b95e-40f4-b08a-81c304a60968

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_d1.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_threshold_ge_nine
import Theorems.hex_f5.hex_2c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_bound_large_primes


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
theorem _root_.solution : PriceBoundLargePrimes priceThreshold :=
  fun D L X Y K hK => price_bound_large_primes D L X Y K (by linarith [price_threshold_ge_nine])
end Formalism.MainNotions.FormalGroupSystem.Pf
