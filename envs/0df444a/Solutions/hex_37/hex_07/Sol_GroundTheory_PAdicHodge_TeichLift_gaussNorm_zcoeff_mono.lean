-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_zcoeff_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:31.429266+00:00
-- url     : https://prove2.me/submissions/c01e6fbc-07d5-4dab-8e30-1a925797b948

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : Γ} {σ ρ : ℝ} (hσ0 : 0 < σ) (hσρ : σ ≤ ρ)
    (hx : ConvergesAt (T.zcoeff x) ρ) : gaussNorm (T.zcoeff x) σ ≤ gaussNorm (T.zcoeff x) ρ := by
  refine gaussNorm_le fun n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [T.zcoeff_of_neg _ hn, norm_zero, zero_mul]; exact gaussNorm_nonneg (hσ0.trans_le hσρ)
  · lift n to ℕ using hn
    refine le_trans ?_ (hx.le_gaussNorm n)
    rw [zpow_natCast, zpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0.le hσρ n) (norm_nonneg _)
end GroundTheory.PAdicHodge.TeichLift
