-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsA_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:55:56.876795+00:00
-- url     : https://prove2.me/submissions/04a84a75-1711-4afa-9092-23b6f38f2f1f

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {φ : Formalism.HC.Frame}
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h t : φ.A) : (bsA h t).val = bsVA h t := by
  obtain ⟨i, hi⟩ := bsVA_mem h t
  show bsVA h t % φ.ord = bsVA h t
  rw [← hi]
  exact Nat.mod_eq_of_lt (Fin.isLt (n := φ.ord) (t + i • h))
end Formalism.MainNotions.Inhab
