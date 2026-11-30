-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.sum_slopeMult_breaks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:24.078498+00:00
-- url     : https://prove2.me/submissions/76fbdd9f-61e1-4c26-beee-2bf87c0d93d8

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Theorems.hex_d6.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_exists_break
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {α β : ℝ}
variable (hα : 0 < α) (hαβ : α ≤ β) (hA : ConvergesAt a α) (hB : ConvergesAt a β) (ha : a ≠ 0)
include hα hαβ hA hB ha
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution :
    ∑ ρ ∈ (breaks_finite hα hαβ hA hB ha).toFinset, slopeMult a ρ =
      highIndex a β - lowIndex a α := by
  classical
  set s := (breaks_finite hα hαβ hA hB ha).toFinset
  set I : ℝ → Finset ℤ := fun ρ => Finset.Ico (lowIndex a ρ) (highIndex a ρ)
  have hmem : ∀ ρ, ρ ∈ s ↔ ρ ∈ breaks a α β := fun ρ => Set.Finite.mem_toFinset _
  have hdisj : (s : Set ℝ).PairwiseDisjoint I := by
    intro ρ hρ ρ' hρ' hne
    rw [Finset.mem_coe, hmem] at hρ hρ'
    have hc := hA.of_le_of_le hB hα hρ.1.1 hρ.1.2
    have hc' := hA.of_le_of_le hB hα hρ'.1.1 hρ'.1.2
    show Disjoint (I ρ) (I ρ')
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [I, Finset.mem_Ico] at hk hk'
    rcases lt_or_gt_of_ne hne with h | h
    · have := highIndex_le_lowIndex (hα.trans_le hρ.1.1) h hc hc' ha
      omega
    · have := highIndex_le_lowIndex (hα.trans_le hρ'.1.1) h hc' hc ha
      omega
  have hLH : lowIndex a α ≤ highIndex a β :=
    (lowIndex_le_highIndex hα hA ha).trans (highIndex_mono hα hαβ hA hB ha)
  have hunion : s.biUnion I = Finset.Ico (lowIndex a α) (highIndex a β) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_Ico, hmem, I]
    constructor
    · rintro ⟨ρ, hρ, hk1, hk2⟩
      have := mem_Icc_indices hα hαβ hA hB ha hρ.1
      omega
    · rintro ⟨hk1, hk2⟩
      obtain ⟨σ, hσ, h1, h2⟩ := exists_break hα hαβ hA hB ha hk1 hk2
      exact ⟨σ, ⟨hσ, by omega⟩, h1, h2⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hunion, Int.card_Ico] at hcard
  have : ∑ ρ ∈ s, slopeMult a ρ = ∑ ρ ∈ s, ((I ρ).card : ℤ) := Finset.sum_congr rfl fun ρ hρ => by
    rw [hmem] at hρ
    simp only [I, Int.card_Ico, slopeMult]
    have := hρ.2
    omega
  rw [this, ← Nat.cast_sum, ← hcard]
  omega
end GroundTheory.PAdicHodge.Laurent
