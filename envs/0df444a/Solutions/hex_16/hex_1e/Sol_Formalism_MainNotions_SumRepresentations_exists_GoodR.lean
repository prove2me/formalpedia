-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.exists_GoodR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:53.144323+00:00
-- url     : https://prove2.me/submissions/be6fb228-e208-4950-bede-62f3347c9bca

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_8b.hex_c2.Thm_Formalism_MainNotions_SumRepresentations_isHeckeGalois_of_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (hO : At.OLarge N A) (i : N.Loc)
    (h : ∃ rq : N.X i → (G H.E N.Om →* GL (Fin R.nV) (Qbar (N.l i))), ∀ x, At.IsHeckeGaloisQ N A i x (rq x)) :
    ∃ r, GoodR N i r := by
  obtain ⟨rq, hq⟩ := h
  choose r Pm hr using fun x => hO i x (rq x) (hq x)
  exact ⟨r, fun x => isHeckeGalois_of_conj N A i x (rq x) (hq x) (r x) (Pm x) (hr x)⟩
end Formalism.MainNotions.SumRepresentations
