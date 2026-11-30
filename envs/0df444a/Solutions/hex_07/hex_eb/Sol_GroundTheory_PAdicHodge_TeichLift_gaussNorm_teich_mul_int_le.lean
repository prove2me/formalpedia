-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_teich_mul_int_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:36:43.581982+00:00
-- url     : https://prove2.me/submissions/2c55acc5-29c6-4fb4-8b4a-aa208d27120b

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {z : L} {V : Γ} (hV : V ∈ T.int) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : gaussNorm (T.zcoeff (T.teich z * V)) ρ ≤ ‖z‖ := by
  rw [T.gaussNorm_zcoeff_mul hρ0 hρ1 (T.convergesAt_teich z ρ) (T.convergesAt_of_mem_int hV hρ0 hρ1),
    T.gaussNorm_teich z hρ0]
  exact mul_le_of_le_one_right (norm_nonneg _) (T.gaussNorm_le_one_of_mem_int hV hρ0 hρ1.le)
end GroundTheory.PAdicHodge.TeichLift
