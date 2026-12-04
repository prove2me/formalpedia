-- Prove2me | solution 1 for Formalism.L2.G.gO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:13:59.923231+00:00
-- url     : https://prove2.me/submissions/e408ee47-643c-4f0f-bdb7-4ffdc3f79e20

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_06.hex_29.Thm_Formalism_L2_G_gW_mem
import Theorems.hex_80.hex_e1.Thm_Formalism_L2_G_sqrtPrime_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
namespace Formalism.L2.G
theorem _root_.solution (z : OO p n) : gO p n z ∈ Oc p := by
  rw [gO_apply]
  exact (Oc p).add_mem (gW_mem p n _) ((Oc p).mul_mem (gW_mem p n _) (sqrtPrime_mem p))
end Formalism.L2.G
