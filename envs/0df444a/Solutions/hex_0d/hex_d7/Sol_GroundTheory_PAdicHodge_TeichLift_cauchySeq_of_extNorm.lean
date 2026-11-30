-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.cauchySeq_of_extNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:50:03.578046+00:00
-- url     : https://prove2.me/submissions/124c224c-a422-4cdd-bca1-765a3260de2e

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
theorem _root_.solution {z : ℕ → T.RobbaExt ρ0}
    (h : ∀ ρ ε, 0 < ε → ∃ J, ∀ j ≥ J, ∀ k ≥ J, T.extNorm ρ0 ρ (z j - z k) < ε) :
    CauchySeq z := by
  rw [cauchySeq_iff']
  intro V hV
  obtain ⟨I, hIfin, ε, hεpos, hε⟩ := T.exists_radii_of_mem_uniformity hV
  have hev : ∀ᶠ q in (atTop : Filter (ℕ × ℕ)), ∀ i ∈ I, T.extNorm ρ0 i (z q.1 - z q.2) < ε i := by
    refine (hIfin.eventually_all).2 fun i _ => ?_
    obtain ⟨J, hJ⟩ := h i (ε i) (hεpos i)
    exact (Filter.eventually_atTop_prod_self'
      (p := fun q : ℕ × ℕ => T.extNorm ρ0 i (z q.1 - z q.2) < ε i)).2 ⟨J, fun j hj k hk => hJ j hj k hk⟩
  filter_upwards [hev] with q hq
  exact hε _ _ hq
end GroundTheory.PAdicHodge.TeichLift
