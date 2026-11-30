-- Prove2me | solution 1 for GlobalTheory.LogCris.Thick.J_le_pdPow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:46:03.475277+00:00
-- url     : https://prove2.me/submissions/5665a35a-12dd-4fb5-ac77-124e44d97463

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}
namespace GlobalTheory.LogCris.Thick
theorem _root_.solution (T : Thick L) : T.J ≤ T.pdPow 1 := by
  intro x hx
  refine Ideal.subset_span ⟨[(1, x)], by simpa using hx, by simp, ?_⟩
  simp [T.δ.dpow_one hx]
end GlobalTheory.LogCris.Thick
