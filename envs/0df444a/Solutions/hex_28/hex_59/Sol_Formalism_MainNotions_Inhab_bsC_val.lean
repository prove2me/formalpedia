-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsC_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:32.959558+00:00
-- url     : https://prove2.me/submissions/5b8078f6-5458-42e5-ad22-dd2f85b37687

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_d5.hex_f9.Thm_Formalism_MainNotions_Inhab_bsVal_mem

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
variable {N : ℕ} [NeZero N]
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h t : ZMod N) : (bsC h t).val = bsVal N h.val t.val := by
  unfold bsC
  rw [ZMod.val_natCast]
  obtain ⟨i, hi⟩ := bsVal_mem N h.val t.val
  rw [← hi, Nat.mod_mod]
end Formalism.MainNotions.Inhab
