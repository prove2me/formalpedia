-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.integer_monomial_mem_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:44:32.447094+00:00
-- url     : https://prove2.me/submissions/78cc993d-bac1-4953-848d-11de401a624d

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_b2.hex_ea.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_integral_poly_iff_map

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
theorem _root_.solution {σ : Type} (m : σ →₀ ℕ) (z : ℤ) : monomial m (z : KK O) ∈ IntPol O σ := by
  exact (mem_integral_poly_iff_map _).2 ⟨monomial m (z : O), by rw [map_monomial, map_intCast]⟩
end Formalism.MainNotions.G.GLWeightTheory
