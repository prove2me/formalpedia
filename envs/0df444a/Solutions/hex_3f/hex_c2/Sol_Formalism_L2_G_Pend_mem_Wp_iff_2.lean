-- Prove2me | solution 2 for Formalism.L2.G.Pend.mem_Wp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:11:42.8123+00:00
-- url     : https://prove2.me/submissions/5c04b6fe-d14c-4ffd-ba76-ac05f855478e

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_7e.hex_f2.Thm_Formalism_L2_G_Pend_range_wToC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution (y : ℂ_[p]) : y ∈ Formalism.MainNotions.GL3Theta.Wp p ↔ ∃ x : WW p, wToC p x = y := by
  have := Set.ext_iff.1 (range_wToC p) y
  exact this.symm
end Formalism.L2.G.Pend
