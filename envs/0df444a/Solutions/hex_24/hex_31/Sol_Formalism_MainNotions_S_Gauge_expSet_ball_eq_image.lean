-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.expSet_ball_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:05:51.523399+00:00
-- url     : https://prove2.me/submissions/beb44983-2fee-4289-8f10-c1fefebf49a6

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
import Theorems.hex_46.hex_46.Thm_Formalism_MainNotions_S_Gauge_expSet_ball_eq
import Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC
import Theorems.hex_db.hex_79.Thm_Formalism_MainNotions_S_Gauge_uMat_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (ρ : ℝ) :
    expSet ε (Metric.ball (0 : gLie ε) ρ) = expC ε '' Metric.ball 0 ρ := by
  rw [← expSet_ball_eq]
  ext g
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, uMat_inj (by rw [uMat_expC, e]; rfl)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (uMat_expC ε t).symm⟩
end Formalism.MainNotions.S.Gauge
