-- Prove2me | solution 1 for GlobalTheory.MomDict.inOK_iff_int_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:37.602551+00:00
-- url     : https://prove2.me/submissions/6fda5be0-80d1-4f06-8ebd-18c73e5ddb17

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomDict
open GlobalTheory.MomOne
namespace GlobalTheory.MomDict
theorem _root_.solution (d : ℕ) (β : ℂ) (k : ℤ) (hβ : β = k + wK d ∨ β = k - wK d) (z : ℂ) :
    InOK d z ↔ ∃ x y : ℤ, z = x + y * β := by
  rcases hβ with rfl | rfl
  · constructor
    · rintro ⟨u, v, rfl⟩; exact ⟨u - v * k, v, by push_cast; ring⟩
    · rintro ⟨x, y, rfl⟩; exact ⟨x + y * k, y, by push_cast; ring⟩
  · constructor
    · rintro ⟨u, v, rfl⟩; exact ⟨u + v * k, -v, by push_cast; ring⟩
    · rintro ⟨x, y, rfl⟩; exact ⟨x + y * k, -y, by push_cast; ring⟩
end GlobalTheory.MomDict
