-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.logM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:58.948053+00:00
-- url     : https://prove2.me/submissions/9067bc1d-5dbe-4386-a9b9-11f4515e38ba

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_ca.hex_0a.Thm_Formalism_MainNotions_S_Gauge_zero_mem_eX
import Theorems.hex_e4.hex_89.Thm_Formalism_MainNotions_S_Gauge_logM_exp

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
theorem _root_.solution : logM n 1 = 0 := by
  have := logM_exp (n := n) zero_mem_eX; rwa [NormedSpace.exp_zero] at this
end Formalism.MainNotions.S.Gauge
