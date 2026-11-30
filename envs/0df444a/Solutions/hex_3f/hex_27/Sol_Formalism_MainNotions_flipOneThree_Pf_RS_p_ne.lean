-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.p_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:15.678352+00:00
-- url     : https://prove2.me/submissions/ba06805b-33bc-4f70-bcc5-e2c95e3bbe90

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RS
theorem _root_.solution : (p : R.O) ≠ 0 := by
  have hs := R.std
  unfold UnramifiedQuadraticSetting at hs
  rw [← hs.1.w_sq]
  exact pow_ne_zero 2 hs.2.1.ne_zero
end RS
end Formalism.MainNotions.flipOneThree.Pf
