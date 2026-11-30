-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_mul_le_4b3feb0d97fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:48.575141+00:00
-- url     : https://prove2.me/submissions/a65508dd-84af-4469-9b4e-f1bb16888d1e

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_a4.hex_9b.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_convergesAt
import Theorems.hex_da.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_gaussNorm_le
import Theorems.hex_82.hex_17.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_zcoeff___pow_1768146d2888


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hΘ : 0 ≤ Θ) (M : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : gaussNorm (T.zcoeff (T.π ^ M * x)) r ≤ r ^ M * Θ := by
  have hπ : ConvergesAt (T.zcoeff (T.π ^ M)) r := by
    rw [T.zcoeff_π_pow]; exact convergesAt_pi_single _ _ _
  rw [T.gaussNorm_zcoeff_mul hr0 hr1 hπ (hx.convergesAt hr0 hr1), T.zcoeff_π_pow,
    gaussNorm_pi_single _ _ hr0, norm_one, one_mul, zpow_natCast]
  exact mul_le_mul_of_nonneg_left (hx.gaussNorm_le hΘ hr0 hr1) (pow_nonneg hr0.le M)
end GroundTheory.PAdicHodge.TeichLift
