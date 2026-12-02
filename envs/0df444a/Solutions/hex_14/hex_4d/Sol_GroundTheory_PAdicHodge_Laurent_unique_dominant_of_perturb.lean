-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.unique_dominant_of_perturb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:28.884183+00:00
-- url     : https://prove2.me/submissions/019d718a-6232-40f7-9833-cc42fb94ca2d

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {N : ℤ}
    (hN : ∀ m, m ≠ N → ‖a m‖ * ρ ^ m < ‖a N‖ * ρ ^ N) (hδ : ConvergesAt (b - a) ρ)
    (hsmall : gaussNorm (b - a) ρ < ‖a N‖ * ρ ^ N) :
    ‖b N‖ * ρ ^ N = ‖a N‖ * ρ ^ N ∧ ∀ m, m ≠ N → ‖b m‖ * ρ ^ m < ‖b N‖ * ρ ^ N := by
  have hρN : 0 < ρ ^ N := zpow_pos hρ N
  have hw : ∀ m, ‖(b - a) m‖ * ρ ^ m < ‖a N‖ * ρ ^ N := fun m =>
    (hδ.le_gaussNorm m).trans_lt hsmall
  have e1 : ‖b N‖ * ρ ^ N = ‖a N‖ * ρ ^ N := by
    have e : b N = a N + (b - a) N := by simp
    have h1 : ‖(b - a) N‖ < ‖a N‖ := by
      rw [← mul_lt_mul_iff_of_pos_right hρN]; exact hw N
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le]
  refine ⟨e1, fun m hm => ?_⟩
  rw [e1]
  have e : b m = a m + (b - a) m := by simp
  rw [e]
  calc ‖a m + (b - a) m‖ * ρ ^ m ≤ max ‖a m‖ ‖(b - a) m‖ * ρ ^ m :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
    _ = max (‖a m‖ * ρ ^ m) (‖(b - a) m‖ * ρ ^ m) := max_mul_of_nonneg _ _ (by positivity)
    _ < ‖a N‖ * ρ ^ N := max_lt (hN m hm) (hw m)
end GroundTheory.PAdicHodge.Laurent
