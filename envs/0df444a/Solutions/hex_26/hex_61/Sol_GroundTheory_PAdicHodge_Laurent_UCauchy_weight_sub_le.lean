-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.UCauchy.weight_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:33:30.815054+00:00
-- url     : https://prove2.me/submissions/0c69e276-383c-4250-b540-eb00b5831fa8

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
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
variable {a b : ℤ → K} {ρ : ℝ}
variable {x : ℕ → ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
namespace UCauchy
theorem _root_.solution (hρ : 0 < ρ) (h : UCauchy x ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ k ≥ K₀, ∀ n, ‖limSeq x n - x k n‖ * ρ ^ n ≤ ε := by
  obtain ⟨K₀, hK⟩ := h ε hε
  refine ⟨K₀, fun k hk n => ?_⟩
  have hj : ∀ j, k ≤ j → ‖x j n - x k n‖ * ρ ^ n ≤ ε := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [hε.le]
    | succ j hkj ih =>
      have e : x (j + 1) n - x k n = (x (j + 1) n - x j n) + (x j n - x k n) := by ring
      rw [e]
      calc ‖(x (j + 1) n - x j n) + (x j n - x k n)‖ * ρ ^ n
          ≤ max ‖x (j + 1) n - x j n‖ ‖x j n - x k n‖ * ρ ^ n :=
            mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
        _ = max (‖x (j + 1) n - x j n‖ * ρ ^ n) (‖x j n - x k n‖ * ρ ^ n) :=
            max_mul_of_nonneg _ _ (by positivity)
        _ ≤ ε := max_le (hK j (hk.trans hkj) n) ih
  have hlim : Tendsto (fun j => ‖x j n - x k n‖ * ρ ^ n) atTop
      (𝓝 (‖limSeq x n - x k n‖ * ρ ^ n)) :=
    (((h.tendsto hρ n).sub_const (x k n)).norm).mul_const _
  exact le_of_tendsto hlim (eventually_ge_atTop k |>.mono hj)
end UCauchy
end GroundTheory.PAdicHodge.Laurent
