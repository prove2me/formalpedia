-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.exists_linear_combination_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:06:25.919971+00:00
-- url     : https://prove2.me/submissions/ea3c62ae-a1b7-468c-97d6-5d1841f094cf

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_a6.hex_ac.Thm_Formalism_MainNotions_LemmaBAlt_standard_words_eq_range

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
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h17 : PathBasisOverRing D) [NeZero n] (R : Type) [CommRing R]
    {G : MvPolynomial (Fin N × Fin n) R} (hG : G ∈ Pol R n B) :
    ∃ l : StandardWordIndex n LL B →₀ R, Finsupp.linearCombination R (columnWord LL B R) l = G := by
  rw [← (h17 R N n LL B).2, standard_words_eq_range] at hG
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG
  exact ⟨l, by rw [Finsupp.linearCombination_apply]; exact hl⟩
end Formalism.MainNotions.LemmaBAlt
