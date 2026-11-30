-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.zcoeff_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:38:10.892093+00:00
-- url     : https://prove2.me/submissions/690d144a-7121-4ddb-82b5-1dfb85d22697

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} {ρ Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ n : ℕ, ‖T.coeff x n‖ * ρ ^ n ≤ Y) (j : ℤ) : ‖T.zcoeff x j‖ * ρ ^ j ≤ Y := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [T.zcoeff_of_neg _ hj, norm_zero, zero_mul]; exact hY
  · lift j to ℕ using hj
    rw [zcoeff_natCast, zpow_natCast]; exact h j
end GroundTheory.PAdicHodge.TeichLift
