-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_ofAll_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:01:41.687039+00:00
-- url     : https://prove2.me/submissions/bfbeb941-e72b-4fc4-8927-95d515a6db62

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
import Theorems.hex_40.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_sub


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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b)
    {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) :
    gaussNorm (T.coeffB (a - b)) ρ = T.extNorm σ ρ (T.ofAll a ha σ - T.ofAll b hb σ) := by
  rw [← ofAll_sub ha hb, extNorm_ofAll]
end GroundTheory.PAdicHodge.TeichLift
