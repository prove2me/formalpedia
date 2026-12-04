-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.highIndex_phiSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:30.619318+00:00
-- url     : https://prove2.me/submissions/682bd653-0cd3-4077-8065-9bd73569ba2a

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_e5.hex_99.Thm_GroundTheory_PAdicHodge_FrobeniusLift_domSet_phiSeq
import Theorems.hex_8c.hex_06.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phiSeq_ne_zero
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_36.hex_32.Thm_GroundTheory_PAdicHodge_Laurent_le_highIndex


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (hφ : ConvergesAt (F.phiSeq f) ρ) (hf0 : f ≠ 0) :
    highIndex (F.phiSeq f) ρ = (F.q : ℤ) * highIndex f (ρ ^ F.q) := by
  have hρ : 0 < ρ := F.r₀_pos.trans_le h1
  have hρq : 0 < ρ ^ F.q := by positivity
  have hφ0 := phiSeq_ne_zero h1 h2 hf hf0
  have hD := domSet_phiSeq h1 h2 hf hf0
  have hq : (0 : ℤ) < F.q := by exact_mod_cast F.q_pos
  refine le_antisymm ?_ (le_highIndex hρ hφ hφ0 ?_)
  · have hm := highIndex_mem hρ hφ hφ0
    rw [hD] at hm
    obtain ⟨n, hn, he⟩ := hm
    rw [← he]
    exact mul_le_mul_of_nonneg_left (le_highIndex hρq hf hf0 hn) hq.le
  · rw [hD]; exact ⟨_, highIndex_mem hρq hf hf0, rfl⟩
end GroundTheory.PAdicHodge.FrobeniusLift
