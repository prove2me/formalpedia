-- Prove2me | solution 1 for Formalism.L2.G.gL_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:30.78915+00:00
-- url     : https://prove2.me/submissions/f62573da-cae4-447b-941a-801c86668d39

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_78.hex_b6.Thm_Formalism_L2_G_gK_alg
import Theorems.hex_0a.hex_33.Thm_Formalism_L2_G_gL_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p n}
namespace Formalism.L2.G
theorem _root_.solution (L : IntermediateField (KO p n) (Om p n)) (z : OO p n) :
    gL L (algebraMap (OO p n) L z) = gO p n z := by
  rw [IsScalarTower.algebraMap_apply (OO p n) (KO p n) L, gL_alg, gK_alg]
end Formalism.L2.G
