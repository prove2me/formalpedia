-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_St_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:49:49.575836+00:00
-- url     : https://prove2.me/submissions/ad2ae35c-fa9a-4ef9-9e58-603abeb0430e

import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
import Theorems.hex_b6.hex_8f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_one_le_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (t : Fin n') : 0 ≤ X.sumSt p K t :=
  Finset.sum_nonneg fun v _ => zero_le_one.trans (sum_one_le_hT t v)
end Formalism.MainNotions.SelectionLemmas.Pf
