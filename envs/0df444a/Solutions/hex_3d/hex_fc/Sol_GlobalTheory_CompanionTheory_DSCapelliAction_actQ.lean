-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DSCapelliAction.actQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:28:54.364932+00:00
-- url     : https://prove2.me/submissions/ba3f4898-3d5a-48e7-bdca-a159e7a518dd

import Mathlib
import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FreeAlgebraActionCapelliDeterminantEqOperator
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_41.hex_ac.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ImportsAlt
import Theorems.hex_18.hex_43.Thm_GlobalTheory_CapelliFreeAction_actU_qdet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DSCapelliAction
namespace GlobalTheory.CompanionTheory.DSCapelliAction
theorem _root_.solution : CompanionTheory.D.DSIC.ActQ := by
  intro n ε H _ _ σ S E h u v
  exact GlobalTheory.CapelliFreeAction.actU_qdet n ε H σ S E (fun a b w => h.act a b w) u v
end GlobalTheory.CompanionTheory.DSCapelliAction
