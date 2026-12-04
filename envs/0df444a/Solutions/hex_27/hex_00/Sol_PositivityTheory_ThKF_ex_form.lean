-- Prove2me | solution 1 for PositivityTheory.ThKF.ex_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:51.480055+00:00
-- url     : https://prove2.me/submissions/0413bced-5390-4c8c-885a-96d98717239b

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Theorems.hex_3f.hex_72.Thm_PositivityTheory_ThKF_mkR_surj
import Theorems.hex_74.hex_73.Thm_PositivityTheory_ThKF_mkR_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)
namespace PositivityTheory.ThKF
theorem _root_.solution (hs : ∀ x y, β x y = starRingEnd ℂ (β y x)) :
    ∃ b : QR β → QR β → ℂ, ∀ x y, b (mkR β x) (mkR β y) = β x y := by
  refine ⟨fun u v => β (mkR_surj β u).choose (mkR_surj β v).choose, fun x y => ?_⟩
  have e : ∀ x, β (mkR_surj β (mkR β x)).choose = β x := fun x => by
    rw [← sub_eq_zero, ← map_sub, ← mkR_eq_zero, map_sub, (mkR_surj β (mkR β x)).choose_spec, sub_self]
  show β _ _ = _
  rw [e x, hs, e y, ← hs]
end PositivityTheory.ThKF
