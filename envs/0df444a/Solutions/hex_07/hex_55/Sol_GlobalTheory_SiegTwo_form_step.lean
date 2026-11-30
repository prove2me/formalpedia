-- Prove2me | solution 1 for GlobalTheory.SiegTwo.form_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:40:56.690156+00:00
-- url     : https://prove2.me/submissions/7f296de6-63ba-4490-9989-78547475e208

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_ea.hex_b6.Thm_GlobalTheory_SiegTwo_Form_ne
import Theorems.hex_67.hex_3f.Thm_GlobalTheory_SiegTwo_Th_step
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution (hM : 0 < M) (hv : ‖v‖ = 1) {j B : ℤ} (h0 : B ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Th (z ^ M) (z ^ (B + M) * v ^ j) = -1 * z ^ (-B) * v ^ (-j) * Th (z ^ M) (z ^ B * v ^ j) ∧
      E (z ^ M) (z ^ (B + M) * v ^ j) = E (z ^ M) (z ^ B * v ^ j) - 1 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hq : ‖z ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hM.ne'
  have ht : z ^ B * v ^ j ≠ 1 := fun h => by
    have := congrArg norm h
    rw [norm_mul, norm_zpow, norm_zpow, hv, one_zpow, mul_one, norm_one,
      zpow_eq_one_iff_right₀ (norm_nonneg _) hz.ne] at this
    exact h0 this
  have := Th_step hq (pow_ne_zero _ hz0) (mul_ne_zero (zpow_ne_zero B hz0) (zpow_ne_zero j hv0)) ht
  rw [show z ^ (B + M) * v ^ j = z ^ M * (z ^ B * v ^ j) by rw [zpow_add₀ hz0, zpow_natCast]; ring, this.1, this.2,
    zpow_neg, zpow_neg, mul_inv]
  exact ⟨by ring, rfl⟩
end GlobalTheory.SiegTwo
