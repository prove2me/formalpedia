-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.ConjPl.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:08:33.761376+00:00
-- url     : https://prove2.me/submissions/f7427ea0-f410-44b8-ab41-5bc5d771d325

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_c5.hex_7b.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.ExistsIdealDenominator
namespace ConjPl
theorem _root_.solution {P P' P'' : HeightOneSpectrum (𝓞 D.host.E)} (h : ConjPl D P P') (h' : ConjPl D P P'') :
    P' = P'' := by
  apply HeightOneSpectrum.ext
  ext y
  obtain ⟨x, hx⟩ := exists_conj D y
  rw [← h x y hx, ← h' x y hx]
end ConjPl
end Formalism.MainNotions.ExistsIdealDenominator
