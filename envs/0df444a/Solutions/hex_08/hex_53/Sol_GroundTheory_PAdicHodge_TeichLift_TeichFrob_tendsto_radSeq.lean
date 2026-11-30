-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.tendsto_radSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:57:32.578821+00:00
-- url     : https://prove2.me/submissions/3ce8c533-c47d-4f2b-8521-eecf6d5ecc96

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_dc.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_radSeq_le_pow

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) (ρ : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun t => (F.radSeq ρ t : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.2.1.le ρ.2.2).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun t => (F.radSeq ρ t).2.1.le) (F.radSeq_le_pow ha ρ) h
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
