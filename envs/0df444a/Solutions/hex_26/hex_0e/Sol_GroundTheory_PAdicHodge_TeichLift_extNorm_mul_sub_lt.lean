-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_mul_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:54:24.776373+00:00
-- url     : https://prove2.me/submissions/7b5e1a81-330c-4b80-87b4-ad69bc0a7cdd

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : T.RobbaExt ρ0} {c e : T.RobbaExt ρ0} {σ : Set.Ioc (0 : ℝ) ρ0}
    (hc : T.extNorm ρ0 σ (x - c) < T.extNorm ρ0 σ x)
    (he : T.extNorm ρ0 σ (y - e) < T.extNorm ρ0 σ y) :
    T.extNorm ρ0 σ (x * y - c * e) < T.extNorm ρ0 σ (x * y) := by
  have hx : 0 < T.extNorm ρ0 σ x := lt_of_le_of_lt (T.extNorm_nonneg σ _) hc
  have hy : 0 < T.extNorm ρ0 σ y := lt_of_le_of_lt (T.extNorm_nonneg σ _) he
  have hE : T.extNorm ρ0 σ e = T.extNorm ρ0 σ y := T.extNorm_eq_of_lt he
  have := T.extNorm_add_le σ (x * (y - e)) ((x - c) * e)
  rw [show x * (y - e) + (x - c) * e = x * y - c * e by ring, extNorm_mul, extNorm_mul, hE] at this
  rw [extNorm_mul]
  refine this.trans_lt (max_lt ?_ ?_)
  · exact mul_lt_mul_of_pos_left he hx
  · exact mul_lt_mul_of_pos_right hc hy
end GroundTheory.PAdicHodge.TeichLift
