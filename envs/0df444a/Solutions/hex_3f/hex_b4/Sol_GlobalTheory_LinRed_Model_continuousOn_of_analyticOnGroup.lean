-- Prove2me | solution 1 for GlobalTheory.LinRed.Model.continuousOn_of_analyticOnGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:07.366721+00:00
-- url     : https://prove2.me/submissions/5970bc67-df88-4dab-93c4-0b0bc0c2d62b

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.LinRed.Model
theorem _root_.solution {G : Set (Matrix (Fin n) (Fin n) ℂ)} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h : AnalyticOnGroup G f) : ContinuousOn f G := fun g hg => by
  obtain ⟨U, F, hU, hgU, hF, hf⟩ := h g hg
  have h1 : ContinuousAt (fun z : Matrix (Fin n) (Fin n) ℂ => F z) g := (hF g hgU).continuousAt
  refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (hf g hgU hg)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hgU)] with z hz hzU
  exact hf z hzU hz
end GlobalTheory.LinRed.Model
