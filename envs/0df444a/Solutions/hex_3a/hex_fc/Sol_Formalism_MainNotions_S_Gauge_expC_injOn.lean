-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.expC_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:52.761693+00:00
-- url     : https://prove2.me/submissions/71e6dfd9-5d6c-40d1-abc2-4caccb66a9bd

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensV
import Theorems.hex_b5.hex_ee.Thm_Formalism_MainNotions_S_Gauge_injOn_thetaExp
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
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : ∃ ρ₀ > 0, Set.InjOn (expC ε) (Metric.ball 0 ρ₀) := by
  obtain ⟨ρ₀, hρ, hinj⟩ := injOn_thetaExp ε
  refine ⟨ρ₀, hρ, fun a ha b hb e => hinj ha hb ?_⟩
  have e2 := congrArg uMat e
  rw [uMat_expC, uMat_expC] at e2
  exact Matrix.of.injective e2
end Formalism.MainNotions.S.Gauge
