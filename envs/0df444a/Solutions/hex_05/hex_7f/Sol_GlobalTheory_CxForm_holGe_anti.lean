-- Prove2me | solution 1 for GlobalTheory.CxForm.holGe_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:03.170163+00:00
-- url     : https://prove2.me/submissions/f4614ce2-99b2-483b-8cb1-38514a8d101a

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf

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
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
theorem _root_.solution {n p q : ℕ} (h : p ≤ q) : holGe n q ≤ holGe n p :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans h hS)
end GlobalTheory.CxForm
