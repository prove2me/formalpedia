-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_mem_annulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:35.371237+00:00
-- url     : https://prove2.me/submissions/f7c8ac25-348c-4959-8b46-05c3c3b8327a

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue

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
theorem _root_.solution (r : ℕ → Set.Ioo (0 : ℝ) 1) (hr0 : Tendsto (fun t => (r t : ℝ)) atTop (𝓝 0))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ r 0) : ∃ s, (r (s + 1) : ℝ) ≤ ρ ∧ ρ ≤ r s := by
  classical
  have hex : ∃ t, (r (t + 1) : ℝ) < ρ := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hr0).eventually (gt_mem_nhds hρ0)
    exact this.exists
  refine ⟨Nat.find hex, (Nat.find_spec hex).le, ?_⟩
  rcases h : Nat.find hex with _ | s
  · exact hρ
  · have := Nat.find_min hex (show s < Nat.find hex by omega)
    exact not_lt.1 this
end GroundTheory.PAdicHodge.TeichLift
