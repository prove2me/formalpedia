-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.RK_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:29.910054+00:00
-- url     : https://prove2.me/submissions/eb8caf8c-948b-4149-8ed2-80f2073d3626

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_50.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_RK_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
include Y
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (x : X.G.Kf) : x ∈ RK X ∨ x⁻¹ ∈ RK X := by
  rw [mem_RK_iff Y, mem_RK_iff Y, map_inv₀]
  exact Y.Oc_val _
end Formalism.MainNotions.FormalGroupSystem.Pf
