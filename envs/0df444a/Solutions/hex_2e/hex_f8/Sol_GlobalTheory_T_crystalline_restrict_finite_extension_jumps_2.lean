-- Prove2me | solution 2 for GlobalTheory.T.crystalline_restrict_finite_extension_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:06.534736+00:00
-- url     : https://prove2.me/submissions/9bae8023-f32c-491c-8f34-0f55eaa0867f

import Mathlib
import Definitions.hex_10.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumps
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_e1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumpsStatement
import Theorems.hex_06.hex_12.Thm_GlobalTheory_Per_ResFinite_adm12_elementDenominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm12 D := by
  first | exact @GlobalTheory.Per.ResFinite.adm12_elementDenominator | exact GlobalTheory.Per.ResFinite.adm12_elementDenominator | (intros; apply GlobalTheory.Per.ResFinite.adm12_elementDenominator <;> assumption)
end _root_.GlobalTheory.T
