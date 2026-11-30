-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:12:45.095106+00:00
-- url     : https://prove2.me/submissions/ef33215c-22d9-42b7-b63b-f25a6735536d

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (t : EL ε) : uMat (expC ε t) = NormedSpace.exp (linT ε t) := by
  rw [uMat_expC, of_thetaExp]
end Formalism.MainNotions.S.Gauge
