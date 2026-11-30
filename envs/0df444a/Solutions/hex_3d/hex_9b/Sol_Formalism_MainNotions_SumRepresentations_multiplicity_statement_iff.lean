-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.multiplicity_statement_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:03:07.7683+00:00
-- url     : https://prove2.me/submissions/2ea8de51-57a0-4c60-a292-ce55b1b23c90

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_25.hex_9e.Thm_Formalism_MainNotions_SumRepresentations_thetaT_injective
import Theorems.hex_2c.hex_9a.Thm_Formalism_MainNotions_SumRepresentations_multiplicity_sum_eq_dimension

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
theorem _root_.solution (i : N.Loc) (hInt : Rows.IsotInternal what₂) (h42 : At.Conclusion42 N A i) :
    At.ConclusionZ N A i ↔ At.ReducedMultiplicityStatement N A i :=
  ⟨fun h hg => ⟨fun x hx Sig hS => ((h hg).1 x hx Sig hS).2, (h hg).2.1⟩,
    fun h hg => ⟨fun x hx Sig hS => ⟨LinearMap.ker_eq_bot.2
        ((thetaT_injective N A i hInt h42).comp Subtype.val_injective), (h hg).1 x hx Sig hS⟩,
      (h hg).2, multiplicity_sum_eq_dimension N A i hInt h42 (h hg).2⟩⟩
end Formalism.MainNotions.SumRepresentations
