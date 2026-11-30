-- Prove2me | solution 1 for GlobalTheory.T.isClosed_specialUnitarySupportedAtPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:54.442133+00:00
-- url     : https://prove2.me/submissions/499a2634-1bb1-49d0-ace3-e0029049aa35

import Mathlib
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSpecialUnitarySupportedAtPlaces
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSpecialUnitarySupportedAtPlacesStatement
import Theorems.hex_b3.hex_63.Thm_GlobalTheory_SUSuppClosed_isClosed_SUSupp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ε : AF F), IsClosed (SUSupp σ J ε) := by
  first | exact @GlobalTheory.SUSuppClosed.isClosed_SUSupp | exact GlobalTheory.SUSuppClosed.isClosed_SUSupp | (intros; apply GlobalTheory.SUSuppClosed.isClosed_SUSupp <;> assumption)
end _root_.GlobalTheory.T
