-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.lamM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:49.710965+00:00
-- url     : https://prove2.me/submissions/b4c1d111-eacc-4b3e-94bb-f9e29c2ed43c

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensV
import Theorems.hex_b5.hex_be.Thm_Formalism_MainNotions_S_Gauge_continuous_expC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (s : ℝ) {B : Set (Formalism.REAL.UJ ε)} (hB : MeasurableSet B) :
    lamM ε s B = ∫⁻ t in expC ε ⁻¹' B ∩ Metric.ball 0 s, jd ε t := by
  have hm : MeasurableSet (expC ε ⁻¹' B) := (continuous_expC ε).measurable hB
  rw [lamM, Measure.map_apply (continuous_expC ε).measurable hB, withDensity_apply _ hm,
    Measure.restrict_restrict hm]
end Formalism.MainNotions.S.Gauge
