-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_pow_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:35.188135+00:00
-- url     : https://prove2.me/submissions/65e96186-414a-44c9-8b6a-661d1526ad9c

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_25.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrob
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res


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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} {x₀ : T.RobbaExt σ}
    (h : F.extFrob σ x₀ = T.res (F.powRadius_le_self σ) x₀) (r : Set.Ioc (0 : ℝ) σ) :
    T.extNorm σ ⟨(r : ℝ) ^ p ^ F.a, pow_pos r.2.1 _,
      (pow_le_of_le_one r.2.1.le (r.2.2.trans σ.2.2.le) F.q_pos.ne').trans r.2.2⟩ x₀ =
      T.extNorm σ r x₀ ^ p ^ F.a := by
  have h1 := F.extNorm_extFrob σ r x₀
  rw [h, extNorm_res] at h1
  exact h1
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
