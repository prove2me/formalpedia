-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_intCast_padicVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:44.751876+00:00
-- url     : https://prove2.me/submissions/040c0415-eb21-4109-a731-03d329b86547

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed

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
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) (z : ℤ) (hz : z ≠ 0) :
    vK p (z : KK O) = ((padicValInt p z : ℚ) : WithTop ℚ) := by
  obtain ⟨-, -, -, hVnat, hVneg, -⟩ := id hV
  have hn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hz
  have e : padicValInt p z = padicValNat p z.natAbs := rfl
  rw [e]
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
    exact hVnat _ hn
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, hVneg]
    exact hVnat _ hn
end Formalism.MainNotions.G.GLWeightTheory
