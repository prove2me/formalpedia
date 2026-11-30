-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.galois_clause_of_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:53:28.249229+00:00
-- url     : https://prove2.me/submissions/202963e8-7982-4cfb-936e-d680b17a1ec1

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_fd.hex_33.Thm_Formalism_MainNotions_SumRepresentations_Del_holds
import Theorems.hex_f0.hex_12.Thm_Formalism_MainNotions_SumRepresentations_At_galois_clause_of_sufficient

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
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (D : D7) (h : AdmA D) (ho : SufficientGaloisClause D) : ConclusionG5 D := fun i =>
  At.galois_clause_of_sufficient D.nd D.naut h.2.2.2.2.2.2.2.2.1 h.1.2.2 h.2.2.2.2.2.1 i (Del_holds D i) (ho i)
end Formalism.MainNotions.SumRepresentations
