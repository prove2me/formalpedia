-- Prove2me | solution 1 for Formalism.L2.G.Pend.iota_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:41.188108+00:00
-- url     : https://prove2.me/submissions/51f61aae-3a12-4b88-83a1-e1e07372228a

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : WQ p n) : iota p n (algebraMap (WQ p n) (QQ p n) x) = algebraMap (OO p n) (KO p n) (jO p n x) :=
  IsFractionRing.lift_algebraMap (inj_WK p n) x
end Formalism.L2.G.Pend
