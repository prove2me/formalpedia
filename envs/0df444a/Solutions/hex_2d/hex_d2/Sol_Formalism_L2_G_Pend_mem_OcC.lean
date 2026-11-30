-- Prove2me | solution 1 for Formalism.L2.G.Pend.mem_OcC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:41.90715+00:00
-- url     : https://prove2.me/submissions/de7ba29d-1cc2-4ad3-95a0-3b8e0fce874f

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : ℂ_[p]) : x ∈ OcC p ↔ ‖x‖ ≤ 1 := Iff.rfl
end Formalism.L2.G.Pend
