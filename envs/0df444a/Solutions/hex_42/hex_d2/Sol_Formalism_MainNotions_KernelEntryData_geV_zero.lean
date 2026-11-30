-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.geV_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:01:40.805407+00:00
-- url     : https://prove2.me/submissions/5d3364cd-0e2e-433b-b3d4-4ff850a25a9a

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_6e.hex_cb.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFormalValuationAllFields

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution (g : ℝ) : geV p Oc (0 : Kc) g := by
  intro a b hb _
  rw [zero_pow hb.ne', zero_mul]
  exact Oc.zero_mem
end Formalism.MainNotions.KernelEntryData
