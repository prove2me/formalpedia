-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tSmall_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:38:18.262343+00:00
-- url     : https://prove2.me/submissions/908009b0-4f0b-44ee-bc88-f63fd4a8e41a

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_0b.hex_36.Thm_GroundTheory_PAdicHodge_Laurent_tSmall_eq_zero
import Theorems.hex_ea.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_norm_tSmall_le
import Theorems.hex_e5.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_norm_le_one
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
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
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hc : ConvergesAt t r) (hμ : gaussNorm t r ≤ μ) {ρ : ℝ}
    (hρ : r ≤ ρ) (hρ1 : ρ < 1) : ConvergesAt (tSmall t) ρ ∧ gaussNorm (tSmall t) ρ ≤ max μ ρ := by
  have hρ0 : 0 < ρ := hr.trans_le hρ
  refine ⟨convergesAt_of_norm_le_one (fun n hn => tSmall_eq_zero t hn) (norm_tSmall_le t) hρ0 hρ1,
    gaussNorm_le fun n => ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [tSmall_eq_zero t hn, norm_zero, zero_mul]; positivity
  · have := hc.le_gaussNorm 0
    simp only [zpow_zero, mul_one] at this ⊢
    exact le_max_of_le_left ((norm_trunc_le _ 0).trans (this.trans hμ))
  · refine le_max_of_le_right ?_
    have h1 : ρ ^ n ≤ ρ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
    rw [zpow_one] at h1
    have := zpow_pos hρ0 n
    nlinarith [norm_tSmall_le t n, norm_nonneg (tSmall t n)]
end GroundTheory.PAdicHodge.Laurent
