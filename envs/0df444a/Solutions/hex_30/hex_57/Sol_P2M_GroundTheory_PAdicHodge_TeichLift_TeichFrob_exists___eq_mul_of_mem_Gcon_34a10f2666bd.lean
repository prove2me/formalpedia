-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_of_mem_Gcon_34a10f2666bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:35:54.056709+00:00
-- url     : https://prove2.me/submissions/e8276d37-2a48-4177-b66c-baafc9d07233

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_d6.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_forall_weight_le
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_34.hex_30.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists___eq_mul_d07ba6bb3095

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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}
variable (F)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) {w : Γ} (hw : w ∈ T.Gcon)
    (hw0 : T.red w ≠ 0) : ∃ y ∈ T.Gcon, T.red y ≠ 0 ∧ F.φ y = w * y := by
  obtain ⟨ρ, hρ⟩ := hw
  set Y := max (gaussNorm (T.zcoeff w) ρ) 1
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hW : gaussNorm (T.zcoeff w) ρ ≤ Y ^ (p ^ F.a - 1) :=
    (le_max_left _ _).trans (le_self_pow₀ hY1 (by have := F.two_le_q ha; omega))
  obtain ⟨y, hy0, hy, hyw⟩ := F.exists_φ_eq_mul ha hw0 ρ.2.1 ρ.2.2 hρ (zero_le_one.trans hY1) hW
  refine ⟨y, ⟨⟨(ρ : ℝ) / 2, by linarith [ρ.2.1], by linarith [ρ.2.2, ρ.2.1]⟩, ?_⟩, hy0, hy⟩
  exact T.convergesAt_of_forall_weight_le (by linarith [ρ.2.1]) (by linarith [ρ.2.1]) hyw
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
