-- Prove2me | solution 1 for GlobalTheory.T.directSum_cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:57:24.996726+00:00
-- url     : https://prove2.me/submissions/1aa6e310-74b5-4749-b8cf-9622b5ab8fdd

import Mathlib
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRight
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_3b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRightStatement
import Theorems.hex_6e.hex_26.Thm_GlobalTheory_WeilDeligne_WD_lpSum_cancel_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a b c : WD h), a.lpSum c = b.lpSum c → a = b := by
  first | exact @GlobalTheory.WeilDeligne.WD.lpSum_cancel_right | exact GlobalTheory.WeilDeligne.WD.lpSum_cancel_right | (intros; apply GlobalTheory.WeilDeligne.WD.lpSum_cancel_right <;> assumption)
end _root_.GlobalTheory.T
