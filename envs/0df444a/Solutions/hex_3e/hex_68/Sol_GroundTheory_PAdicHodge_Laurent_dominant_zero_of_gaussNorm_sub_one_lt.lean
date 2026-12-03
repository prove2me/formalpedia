-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.dominant_zero_of_gaussNorm_sub_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:58.907036+00:00
-- url     : https://prove2.me/submissions/5fa5e174-9ca8-40c7-92cd-36ff9556cbc0

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hρ : 0 < ρ) {u : ℤ → K} (hu : ConvergesAt u ρ)
    (h1 : gaussNorm (u - Pi.single 0 1) ρ < 1) :
    u ≠ 0 ∧ lowIndex u ρ = 0 ∧ highIndex u ρ = 0 := by
  have hv : ConvergesAt (u - Pi.single 0 1) ρ := hu.sub hρ (convergesAt_single 0 1 ρ)
  have hw : ∀ m : ℤ, ‖(u - (Pi.single 0 (1 : K) : ℤ → K)) m‖ * ρ ^ m < 1 := fun m =>
    (hv.le_gaussNorm m).trans_lt h1
  have hu0 : ‖u 0‖ = 1 := by
    have := hw 0
    simp only [Pi.sub_apply, Pi.single_eq_same, zpow_zero, mul_one] at this
    have e : u 0 = 1 + (u 0 - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne'),
      norm_one, max_eq_left this.le]
  have hne : u ≠ 0 := fun h => by rw [h] at hu0; simp at hu0
  have hweight : ∀ m, m ≠ 0 → ‖u m‖ * ρ ^ m < ‖u 0‖ * ρ ^ (0 : ℤ) := by
    intro m hm
    have := hw m
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hm, sub_zero] at this
    rw [hu0, zpow_zero, mul_one]; exact this
  have hg : gaussNorm u ρ = 1 := by
    refine le_antisymm (gaussNorm_le fun m => ?_) ?_
    · by_cases hm : m = 0
      · subst hm; rw [hu0, zpow_zero, mul_one]
      · have := hweight m hm; rw [hu0, zpow_zero, mul_one] at this; exact this.le
    · have := hu.le_gaussNorm 0; rwa [hu0, zpow_zero, mul_one] at this
  have hdom : domSet u ρ = {0} := by
    ext m
    simp only [domSet, Set.mem_setOf_eq, hg, Set.mem_singleton_iff]
    constructor
    · intro h; by_contra hm; have := hweight m hm; rw [hu0, zpow_zero, mul_one] at this; linarith
    · rintro rfl; rw [hu0, zpow_zero, mul_one]
  exact ⟨hne, by rw [lowIndex, hdom, csInf_singleton], by rw [highIndex, hdom, csSup_singleton]⟩
end GroundTheory.PAdicHodge.Laurent
