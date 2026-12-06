-- Prove2me | solution 2 for GlobalTheory.Per.ResFinite.adm12_elementDenominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:09.441358+00:00
-- url     : https://prove2.me/submissions/5bb390b4-f182-4121-8b65-16439899ebd8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_a1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeJumpMultiplicityRestrictFiniteExtStatement
import Definitions.hex_10.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumps
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_DRFil_isDR_of_isCrys
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_4d.hex_8a.Thm_GlobalTheory_Per_TiedRestrict_restrict_crys_deRham
import Theorems.hex_5d.hex_1c.Thm_GlobalTheory_T_hodgeJumpMultiplicity_restrict_finite_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.ResFinite
namespace GlobalTheory.Per.ResFinite
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm12 D := by
  intro D l _ K K' hKK hle LL T hc
  have hT := D.locT l
  have hdr := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l (D.loc l) (D.locA l) hT K' LL T.V T.ρ hc).1
  refine ⟨?_, ?_⟩
  · exact (GlobalTheory.Per.TiedRestrict.restrict_crys_deRham l (D.loc l) (D.locA l) hT K' K LL hKK T.V T.ρ).1 hc
  · intro τ a
    exact GlobalTheory.T.hodgeJumpMultiplicity_restrict_finite_ext l (D.loc l) (D.locA l) hT K' K LL hKK T.V T.ρ hdr τ a
end GlobalTheory.Per.ResFinite
