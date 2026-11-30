-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.kfr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:11:51.763043+00:00
-- url     : https://prove2.me/submissions/311f4309-8b84-4ad4-9c63-603b6a45c952

import Definitions.hex_5c.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillOfEmpty
import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
import Theorems.hex_ba.hex_7a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kfr_lt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hV : F.Valid L₁ N₁) (j : ℤ) {a b : ℕ} (hab : a ≤ b) (hb : b < r) : F.fr j a ≤ F.fr j b := by
  rcases hab.lt_or_eq with h | h
  · exact (kfr_lt F hV j h hb).le
  · subst h
    exact le_rfl
end Formalism.MainNotions.SelectionLemmas.Pf
