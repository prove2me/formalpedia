-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.dvr_order_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:08:55.236903+00:00
-- url     : https://prove2.me/submissions/303dbb0f-4b00-4958-8a17-f24aa436b5d7

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_ed.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_coe_addVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : dvrOrderNat (a * b) = dvrOrderNat a + dvrOrderNat b := by
  have h1 := dvr_order_coe_addVal (mul_ne_zero ha hb)
  rw [(IsDiscreteValuationRing.addVal O).map_mul, ← dvr_order_coe_addVal ha, ← dvr_order_coe_addVal hb] at h1
  exact_mod_cast h1
end Formalism.MainNotions.G.GLWeightTheory
