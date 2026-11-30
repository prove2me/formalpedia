-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.fr_zero_le_eFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:18:52.160439+00:00
-- url     : https://prove2.me/submissions/12b561ce-35f9-4b8f-8343-bda5261b42d5

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_4d.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution [NeZero r] (hV : F.Valid L₁ N₁) (j : ℤ) : F.fr j 0 ≤ eFr F j := by
  exact fr_zero_le hV j (r - 1) (by have := NeZero.pos r; omega)
end Formalism.MainNotions.SelectionLemmas.Pf
