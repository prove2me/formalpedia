-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_properties_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:08.841057+00:00
-- url     : https://prove2.me/submissions/3297c8f2-5463-4161-85cd-cfd4b236fd23

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_mul_alt
import Theorems.hex_77.hex_e1.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_neg
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_add_ge_min
import Theorems.hex_11.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_natCast_padicVal
import Theorems.hex_74.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_nonneg_iff_integral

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
theorem _root_.solution {p : ℕ} (hp : p.Prime) (S : UniformizedDVR p O) : ValuationProperties p O := by
  unfold ValuationProperties
  exact ⟨valuation_zero_alt p, valuation_mul_alt p, valuation_add_ge_min p, fun m hm => valuation_natCast_padicVal hp S m hm, valuation_neg p,
    valuation_nonneg_iff_integral S⟩
end Formalism.MainNotions.G.GLWeightTheory
