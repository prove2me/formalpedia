-- Prove2me | solution 1 for GlobalTheory.T.subbundle_frame_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:44.078378+00:00
-- url     : https://prove2.me/submissions/72491ec3-ce15-4efe-b942-9673a1d7f3b1

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExists
import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExistsStatement
import Theorems.hex_d2.hex_6f.Thm_GlobalTheory_VB_exists_isFrame_sub_of_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {N : ℕ} (P : VB.Sub F) (c : Fin N → Γ(F, U)), VB.IsFrame c → ∀ (l : ℕ), l ≤ N → (∀ (V : X.Opens) (h : V ≤ U) (a : Fin N → Γ(X, V)), (∑ j, a j • resM F h (c j)) ∈ P.sec V ↔ ∀ j : Fin N, l ≤ (j : ℕ) → a j = 0) → ∃ e : Fin l → Γ(P.toMod, U), VB.IsFrame e := by
  first | exact @GlobalTheory.VB.exists_isFrame_sub_of_vanishing | exact GlobalTheory.VB.exists_isFrame_sub_of_vanishing | (intros; apply GlobalTheory.VB.exists_isFrame_sub_of_vanishing <;> assumption)
end _root_.GlobalTheory.T
