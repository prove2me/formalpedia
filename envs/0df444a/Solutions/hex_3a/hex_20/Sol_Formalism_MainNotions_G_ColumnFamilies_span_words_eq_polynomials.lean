-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.span_words_eq_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:09:30.10051+00:00
-- url     : https://prove2.me/submissions/06fda65a-d018-4c30-aaad-2ebd1ed3541c

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring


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
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] : Submodule.span R (Set.range (wd LL B R)) = Pol R n B := by
  rw [← (standardPath_basis_any_ring R N n LL B).2]
  congr 1
  ext G
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.1, x.1.2, x.2, rfl⟩
  · rintro ⟨P, I, hI, rfl⟩
    exact ⟨⟨(P, I), hI⟩, rfl⟩
end Formalism.MainNotions.G.ColumnFamilies
