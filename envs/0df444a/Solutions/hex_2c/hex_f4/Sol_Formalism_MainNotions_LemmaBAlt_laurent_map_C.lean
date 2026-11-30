-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.laurent_map_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:19:08.110539+00:00
-- url     : https://prove2.me/submissions/7f5654df-77cd-4307-8ced-eadf6181bdc9

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (x : GLCoord R n) : laurentBaseChange φ n (LaurentPolynomial.C x) = LaurentPolynomial.C (coordinateMap φ n x) := by
  rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _
end Formalism.MainNotions.LemmaBAlt
