-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.memLocalization_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:22.304266+00:00
-- url     : https://prove2.me/submissions/e5eaa143-6130-43fd-9ff8-8e78891d6f83

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_00.hex_46.Thm_Formalism_MainNotions_BridgeLemma_mul_notMem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} {a : 𝓞 F} (ha : a ∉ p.asIdeal) {x : E}
    (h : atP p I (algebraMap F E (a : F) * x)) : atP p I x := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b * a, mul_notMem hb ha, ?_⟩
  rw [show ((b * a : 𝓞 F) : F) = (b : F) * (a : F) from rfl, map_mul, mul_assoc]
  exact h
end Formalism.MainNotions.BridgeLemma
