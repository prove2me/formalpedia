-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ofRad_ofAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:29.644419+00:00
-- url     : https://prove2.me/submissions/85dc7da6-e917-4e92-b540-29b72c0582c7

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_8e.hex_ce.Thm_GroundTheory_PAdicHodge_TeichLift_res_ofAll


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
theorem _root_.solution (b : T.B) (hb : T.ConvAll b) (σ σ' : Set.Ioo (0 : ℝ) 1) :
    T.ofRad σ (T.ofAll b hb σ) = T.ofRad σ' (T.ofAll b hb σ') := by
  let m : Set.Ioo (0 : ℝ) 1 := ⟨min σ σ', lt_min σ.2.1 σ'.2.1, (min_le_left _ _).trans_lt σ.2.2⟩
  have h1 : (m : ℝ) ≤ σ := min_le_left _ _
  have h2 : (m : ℝ) ≤ σ' := min_le_right _ _
  rw [← T.ofRad_res h1, res_ofAll, ← T.ofRad_res h2, res_ofAll]
end GroundTheory.PAdicHodge.TeichLift
