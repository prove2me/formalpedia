-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.mem_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:47:03.978017+00:00
-- url     : https://prove2.me/submissions/674d4f80-f5b8-40f6-8df5-752d2cedc6b2

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable (LL : Type*) [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {LL}
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution {d : ℕ} (P : Submodule LL (Fin d → LL)) {a : O} (ha : a ≠ 0) {y : Fin d → LL}
    (h : a • y ∈ P) : y ∈ P := by
  have hne : algebraMap O LL a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O LL)).2 ha
  have h' : algebraMap O LL a • y ∈ P := by rwa [algebraMap_smul]
  exact (Submodule.smul_mem_iff P hne).1 h'
end Formalism.MainNotions.UnusedSlot80.UnivF
