-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:44.303104+00:00
-- url     : https://prove2.me/submissions/db321dfe-6d3a-4b45-9e3a-b5e22da8d7ad

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_3a.hex_98.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_mul
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_f1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_eq_of_fraction
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_fraction_of_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (p : ℕ) (x y : KK O) : vK p (x * y) = vK p x + vK p y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, valuation_zero_alt, top_add]
  by_cases hy : y = 0
  · rw [hy, mul_zero, valuation_zero_alt, add_top]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_fraction_of_ne_zero x hx
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_fraction_of_ne_zero y hy
  have hxy : x * y * algebraMap O (KK O) (b * d) = algebraMap O (KK O) (a * c) := by
    rw [map_mul, map_mul, ← hab, ← hcd]; ring
  rw [valuation_eq_of_fraction p x a b ha hb hab, valuation_eq_of_fraction p y c d hc hd hcd,
    valuation_eq_of_fraction p (x * y) (a * c) (b * d) (mul_ne_zero ha hc) (mul_ne_zero hb hd) hxy,
    dvr_order_mul ha hc, dvr_order_mul hb hd, ← WithTop.coe_add]
  congr 1
  push_cast
  ring
end Formalism.MainNotions.G.GLWeightTheory
