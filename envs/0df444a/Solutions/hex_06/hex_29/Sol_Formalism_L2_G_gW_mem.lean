-- Prove2me | solution 1 for Formalism.L2.G.gW_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:56.054374+00:00
-- url     : https://prove2.me/submissions/bf34f1f5-4116-41a2-9f6d-8d4d55f9593c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_de.hex_14.Thm_Formalism_L2_G_witt_mem_integers_Cp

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
theorem _root_.solution (a : W2 p n) : gW p n a ∈ Oc p := by
  rw [gW, RingHom.comp_apply, IsScalarTower.algebraMap_apply (WW p) (K0 p) (Kc p)]
  exact witt_mem_integers_Cp p _
end Formalism.L2.G
