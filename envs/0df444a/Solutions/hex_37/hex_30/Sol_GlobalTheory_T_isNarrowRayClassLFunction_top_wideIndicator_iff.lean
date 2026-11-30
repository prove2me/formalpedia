-- Prove2me | solution 1 for GlobalTheory.T.isNarrowRayClassLFunction_top_wideIndicator_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:15.931585+00:00
-- url     : https://prove2.me/submissions/6641137e-7510-4463-b4f7-57541c319556

import Mathlib
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIff
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_7d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIffStatement
import Theorems.hex_17.hex_27.Thm_GlobalTheory_ZetaDenom_isRayL_top_wideInd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (C : ClassGroup (𝓞 F)) (Z : ℂ → ℂ), IsRayL (⊤ : Ideal (𝓞 F)) (wideInd C) Z ↔ IsClassZeta C Z := by
  first | exact @GlobalTheory.ZetaDenom.isRayL_top_wideInd_iff | exact GlobalTheory.ZetaDenom.isRayL_top_wideInd_iff | (intros; apply GlobalTheory.ZetaDenom.isRayL_top_wideInd_iff <;> assumption)
end _root_.GlobalTheory.T
