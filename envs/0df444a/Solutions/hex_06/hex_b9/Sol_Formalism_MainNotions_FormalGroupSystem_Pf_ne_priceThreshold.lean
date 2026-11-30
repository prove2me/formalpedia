-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ne_priceThreshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:28.127824+00:00
-- url     : https://prove2.me/submissions/3ea27b3b-630b-46a4-90df-d24aa1a82cc7

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_65.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_bound_small_primes
import Theorems.hex_40.hex_a5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_priceBoundLargePrimes_priceThreshold
import Theorems.hex_0c.hex_cf.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_priceBound_of_largePrimes_of_smallPrimes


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
theorem _root_.solution : PriceBound priceThreshold :=
  priceBound_of_largePrimes_of_smallPrimes priceThreshold priceBoundLargePrimes_priceThreshold price_bound_small_primes
end Formalism.MainNotions.FormalGroupSystem.Pf
