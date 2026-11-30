-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.plGw_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:49:27.443052+00:00
-- url     : https://prove2.me/submissions/07c2d8b4-dc7f-4c76-a319-5e0798b7aab4

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_9a.hex_eb.Thm_Formalism_MainNotions_SumRepresentations_not_over_of_ne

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
theorem _root_.solution (i : N.Loc) (k : Fin 2) (hk : H.g k ≠ N.l i) (v : N.PlG k) :
    IsSplitPl H (A.plGw k v) := by
  refine N.SQ_split i _ (Or.inl ((N.S_def i _).2 ⟨?_, ?_⟩))
  · have := A.plGw_over k v
    fin_cases k
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
  · exact not_over_of_ne (H.g_prime k) (N.lPrime i).out hk (A.plGw_over k v)
end Formalism.MainNotions.SumRepresentations
