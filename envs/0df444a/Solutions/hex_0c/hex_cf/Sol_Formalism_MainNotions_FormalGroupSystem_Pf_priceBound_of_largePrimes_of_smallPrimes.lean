-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.priceBound_of_largePrimes_of_smallPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:43:51.235831+00:00
-- url     : https://prove2.me/submissions/0bbda284-2e48-4146-a497-0c97c9eb9e4c

import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice
import Definitions.hex_6f.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundSmallPrimes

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
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h1 : PriceBoundLargePrimes C₀) (h2 : PriceBoundSmallPrimes) : PriceBound C₀ := by
  intro D L X Y K hK1 hK2 hS hT hL u w hg _ t0 ht0 j hj
  rcases le_or_gt (L.sc.p0 D.R.k) ((D.what₂.places.resChar w : ℕ) : ℝ) with h | h
  · exact h1 D L X Y K hK1 hS hT hL u w hg h t0 ht0 j hj
  · exact h2 D L X Y K hK2 hS hT hL u w hg h t0 ht0 j hj
end Formalism.MainNotions.FormalGroupSystem.Pf
