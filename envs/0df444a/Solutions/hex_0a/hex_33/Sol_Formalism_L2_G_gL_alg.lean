-- Prove2me | solution 1 for Formalism.L2.G.gL_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:50.316175+00:00
-- url     : https://prove2.me/submissions/b2e57165-36df-4051-a322-c0a489ba999b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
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
theorem _root_.solution (L : IntermediateField (KO p n) (Om p n)) (y : KO p n) :
    gL L (algebraMap (KO p n) L y) = gK p n y := by
  unfold gL
  letI : Algebra (KO p n) (Kc p) := (gK p n).toAlgebra
  exact (IsAlgClosed.lift : L →ₐ[KO p n] Kc p).commutes y
end Formalism.L2.G
