-- Prove2me | solution 1 for Formalism.L2.Ker.ab_val_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:51:13.410712+00:00
-- url     : https://prove2.me/submissions/a0e77827-e690-4876-8cf6-0faa2efaf5e1

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_fe.hex_14.Thm_Formalism_L2_Ker_ab_int_star
import Theorems.hex_e3.hex_60.Thm_Formalism_L2_Ker_ab_cO_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (a : E) : (conjPrime₂ P).valuation E (star a) = P.valuation E a := by
  obtain ⟨r, s, _, hrs⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
  rw [← hrs, star_div₀, ← ab_cO_coe, ← ab_cO_coe, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    ab_int_star, ab_int_star]
end Formalism.L2.Ker
