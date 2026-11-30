-- Prove2me | solution 1 for GlobalTheory.LinRed.Model.analyticOnGroup_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:26.270727+00:00
-- url     : https://prove2.me/submissions/5cb7a5eb-87ca-4185-a0e3-548b043cf9d6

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
theorem _root_.solution (G : Set (Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    AnalyticOnGroup G fun g => g i j := fun g₀ _ =>
  ⟨Set.univ, fun z => z i j, isOpen_univ, trivial, fun z _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt z, fun _ _ _ => rfl⟩
end GlobalTheory.LinRed.Model
