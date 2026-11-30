-- Prove2me | solution 1 for LateralTheory.DivDb.isLac_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:46:52.673778+00:00
-- url     : https://prove2.me/submissions/2aa36e35-15d0-48f4-abe9-4d2b3081d574

import Mathlib
import Definitions.hex_27.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_DivWCoreLacUseType
import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ} {Γ : Type} [Group Γ]
namespace LateralTheory.DivDb
theorem _root_.solution {e : Fin n → C} (h : IsLac e) : Function.Injective e := fun i j hij => by
  by_contra hne
  exact h {i} {j} (by simp) (by simp) (by simpa using hne) (by simp [hij])
end LateralTheory.DivDb
