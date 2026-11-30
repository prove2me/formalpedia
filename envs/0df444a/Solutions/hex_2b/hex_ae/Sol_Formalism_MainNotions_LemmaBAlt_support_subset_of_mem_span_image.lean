-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.support_subset_of_mem_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:19.69874+00:00
-- url     : https://prove2.me/submissions/fa5858b5-4cc0-432a-b7f3-2647caa0c6f9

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
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : ι → M}
    (hv : LinearIndependent R v) (l : ι →₀ R) (s : Set ι)
    (h : Finsupp.linearCombination R v l ∈ Submodule.span R (v '' s)) : (l.support : Set ι) ⊆ s := by
  obtain ⟨l', hl', e⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 h
  have : l' = l := hv e
  subst this
  exact (Finsupp.mem_supported R _).1 hl'
end Formalism.MainNotions.LemmaBAlt
