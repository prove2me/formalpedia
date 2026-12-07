-- Prove2me | solution 2 for GlobalTheory.T.firstCharacter_trivial_wildInertia_typePrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:00.225332+00:00
-- url     : https://prove2.me/submissions/b81f03a5-392c-4917-bac0-2a669d300929

import Mathlib
import Definitions.hex_c2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrime
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrimeStatement
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_79.hex_af.Thm_GlobalTheory_ChiTame_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main
import Theorems.hex_7e.hex_d8.Thm_GlobalTheory_WildSetSQ_main
import Theorems.hex_92.hex_71.Thm_GlobalTheory_WildUnipotent_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k), D.nd.l i ≠ D.host.g k → ∀ s ∈ wildSet D.nd (D.nd.plOm.1 (D.naut.plGw k v)), D.nd.chi i 1 s = 1 := by
  first | exact @GlobalTheory.ChiTame.main | exact GlobalTheory.ChiTame.main | (intros; apply GlobalTheory.ChiTame.main <;> assumption)
end _root_.GlobalTheory.T
