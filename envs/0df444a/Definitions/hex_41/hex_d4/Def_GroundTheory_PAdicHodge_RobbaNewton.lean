-- Prove2me | Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
-- name    : GroundTheory_PAdicHodge_RobbaNewton
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:56.701858+00:00
-- url     : https://prove2.me/theorems/41d4b0f1-148d-450c-b30c-1a5fb45f911d
-- title:
--   Robba Newton
-- statement:
--   Definitions and structural lemmas for Robba Newton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_a3.hex_ce.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_le_of_le
import Theorems.hex_a8.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_le_lowIndex
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
namespace Laurent
variable {a b : ℤ → K} {ρ : ℝ}
def slopeMult (a : ℤ → K) (ρ : ℝ) : ℤ := highIndex a ρ - lowIndex a ρ
end Laurent
namespace Laurent
variable {a : ℤ → K} {α β : ℝ}
theorem lowIndex_mono {ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') (h : ConvergesAt a ρ)
    (h' : ConvergesAt a ρ') (ha : a ≠ 0) : lowIndex a ρ ≤ lowIndex a ρ' := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (lowIndex_le_highIndex hρ h ha).trans (highIndex_le_lowIndex hρ hlt h h' ha)
  · exact le_rfl
theorem highIndex_mono {ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') (h : ConvergesAt a ρ)
    (h' : ConvergesAt a ρ') (ha : a ≠ 0) : highIndex a ρ ≤ highIndex a ρ' := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (highIndex_le_lowIndex hρ hlt h h' ha).trans (lowIndex_le_highIndex (hρ.trans hlt) h' ha)
  · exact le_rfl
def breaks (a : ℤ → K) (α β : ℝ) : Set ℝ :=
  {ρ | ρ ∈ Set.Icc α β ∧ lowIndex a ρ < highIndex a ρ}
section Finite
variable (hα : 0 < α) (hαβ : α ≤ β) (hA : ConvergesAt a α) (hB : ConvergesAt a β) (ha : a ≠ 0)
include hα hαβ hA hB ha
theorem mem_Icc_indices {ρ : ℝ} (hρ : ρ ∈ Set.Icc α β) :
    lowIndex a α ≤ lowIndex a ρ ∧ highIndex a ρ ≤ highIndex a β := by
  have hc := hA.of_le_of_le hB hα hρ.1 hρ.2
  exact ⟨lowIndex_mono hα hρ.1 hA hc ha, highIndex_mono (hα.trans_le hρ.1) hρ.2 hc hB ha⟩
theorem breaks_finite : (breaks a α β).Finite := by
  refine Set.Finite.of_finite_image (f := fun ρ => lowIndex a ρ)
    ((Set.finite_Icc (lowIndex a α) (highIndex a β)).subset ?_) ?_
  · rintro _ ⟨ρ, hρ, rfl⟩
    have := mem_Icc_indices hα hαβ hA hB ha hρ.1
    exact ⟨this.1, hρ.2.le.trans this.2⟩
  · intro ρ hρ ρ' hρ' he
    simp only at he
    have hc := hA.of_le_of_le hB hα hρ.1.1 hρ.1.2
    have hc' := hA.of_le_of_le hB hα hρ'.1.1 hρ'.1.2
    rcases lt_trichotomy ρ ρ' with h | h | h
    · have := highIndex_le_lowIndex (hα.trans_le hρ.1.1) h hc hc' ha
      have := hρ.2
      omega
    · exact h
    · have := highIndex_le_lowIndex (hα.trans_le hρ'.1.1) h hc' hc ha
      have := hρ'.2
      omega
end Finite
end Laurent
namespace Robba
variable [CompleteSpace K]
end Robba
end GroundTheory.PAdicHodge


