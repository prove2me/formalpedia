-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.tendsto_of_extNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:02:48.491337+00:00
-- url     : https://prove2.me/submissions/83299453-05af-4f2d-9511-2a910e988484

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Theorems.hex_7d.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_exists_radii_of_mem_uniformity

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
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {z : ℕ → T.RobbaExt ρ0} {x : T.RobbaExt ρ0}
    (h : ∀ ρ, Tendsto (fun j => T.extNorm ρ0 ρ (x - z j)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 x) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨V, hV, hVs⟩ := UniformSpace.mem_nhds_iff.1 hs
  obtain ⟨I, hIfin, ε, hεpos, hε⟩ := T.exists_radii_of_mem_uniformity hV
  have hev : ∀ᶠ j in atTop, ∀ i ∈ I, T.extNorm ρ0 i (x - z j) < ε i :=
    (hIfin.eventually_all).2 fun i _ => (h i).eventually (gt_mem_nhds (hεpos i))
  filter_upwards [hev] with j hj
  exact hVs (hε x (z j) hj)
end GroundTheory.PAdicHodge.TeichLift
