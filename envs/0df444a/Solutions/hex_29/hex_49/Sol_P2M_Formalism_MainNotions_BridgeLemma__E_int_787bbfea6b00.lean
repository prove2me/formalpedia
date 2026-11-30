-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:12:47.516088+00:00
-- url     : https://prove2.me/submissions/8e686974-a57e-481f-91d6-b568babadcc1

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (z : 𝓞 E) : A.ιE (z : E) ∈ A.O := by
  rw [A.O_def]
  have hz : IsIntegral ℤ (A.ιE (z : E)) := IsIntegral.map A.ιE.toIntAlgHom z.isIntegral_coe
  first
  | exact hz.tower_top
  | exact IsIntegral.tower_top (A := 𝒪[A.Fp]) hz
end Formalism.MainNotions.BridgeLemma
