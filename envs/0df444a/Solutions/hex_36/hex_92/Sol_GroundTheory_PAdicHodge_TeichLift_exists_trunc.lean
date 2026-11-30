-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:57:35.989122+00:00
-- url     : https://prove2.me/submissions/72342b9b-19e6-4a38-9dbd-0047b0219101

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_56.hex_8c.Thm_GroundTheory_PAdicHodge_TeichLift_exists_weight_le_of_convergesAt
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_c1.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_eq_num_mul
import Theorems.hex_0a.hex_ea.Thm_GroundTheory_PAdicHodge_TeichLift_mul_pow_eq_of_invSelf
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_e1.hex_71.Thm_GroundTheory_PAdicHodge_convergesAt_of_norm_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {τ : ℝ} {b : T.B} (hb : ConvergesAt (T.coeffB b) τ) {ε : ℝ}
    (hε : 0 < ε) : ∃ d : T.B, T.ConvAll d ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ τ →
      ConvergesAt (T.coeffB (b - d)) ρ ∧ gaussNorm (T.coeffB (b - d)) ρ ≤ ε := by
  obtain ⟨K0, hK0⟩ := exists_weight_le_of_convergesAt hb hε
  obtain ⟨M, hMN, hMK⟩ : ∃ M : ℕ, T.den b ≤ M ∧ K0 ≤ (M : ℤ) - T.den b :=
    ⟨T.den b + K0.toNat, by omega, by omega⟩
  refine ⟨algebraMap Γ T.B (T.partialSum (T.num b) M) * IsLocalization.Away.invSelf T.π ^ T.den b, ?_, ?_⟩
  · intro ρ hρ0 hρ1
    refine convergesAt_of_eventually hρ0 (T.coeffB_neg_exists _) fun δ hδ => ⟨(M : ℤ) - T.den b, fun k hk => ?_⟩
    rw [T.coeffB_eq (T.mul_pow_eq_of_invSelf _)]
    simp only
    lift k + (T.den b : ℤ) to ℕ using (by omega) with j hj
    rw [zcoeff_natCast, partialSum, coeff_finSum, if_neg (by omega), norm_zero, zero_mul]
    exact hδ.le
  · have hbd : b - algebraMap Γ T.B (T.partialSum (T.num b) M) * IsLocalization.Away.invSelf T.π ^ T.den b =
        algebraMap Γ T.B (T.num b - T.partialSum (T.num b) M) * IsLocalization.Away.invSelf T.π ^ T.den b := by
      rw [map_sub, sub_mul, ← T.eq_num_mul b]
    have hcb : ∀ k, T.coeffB (b - algebraMap Γ T.B (T.partialSum (T.num b) M) *
        IsLocalization.Away.invSelf T.π ^ T.den b) k =
          if k + (T.den b : ℤ) < M then 0 else T.coeffB b k := by
      intro k
      rw [hbd, T.coeffB_eq (T.mul_pow_eq_of_invSelf _), T.coeffB_eq (T.num_spec b)]
      simp only
      rcases lt_or_ge (k + (T.den b : ℤ)) 0 with h | h
      · rw [T.zcoeff_of_neg _ h, T.zcoeff_of_neg _ h, if_pos (by omega)]
      · lift k + (T.den b : ℤ) to ℕ using h with j hj
        rw [zcoeff_natCast, zcoeff_natCast, coeff_sub_partialSum]
        by_cases hjM : j < M
        · rw [if_pos hjM, if_pos (by exact_mod_cast hjM)]
        · rw [if_neg hjM, if_neg (by exact_mod_cast hjM)]
    intro ρ hρ0 hρτ
    have hbρ : ConvergesAt (T.coeffB b) ρ := convergesAt_of_le (T.coeffB_neg_exists b) hb hρ0 hρτ
    have hle : ∀ k, ‖T.coeffB (b - algebraMap Γ T.B (T.partialSum (T.num b) M) *
        IsLocalization.Away.invSelf T.π ^ T.den b) k‖ ≤ ‖T.coeffB b k‖ := fun k => by
      rw [hcb]; split_ifs <;> simp
    refine ⟨(convergesAt_of_norm_le hρ0 hle hbρ).1, gaussNorm_le fun k => ?_⟩
    rw [hcb]
    split_ifs with hk
    · rw [norm_zero, zero_mul]; exact hε.le
    · have hk0 : 0 ≤ k := by omega
      refine le_trans ?_ (hK0 k (by omega))
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      lift k to ℕ using hk0
      rw [zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ hρ0.le hρτ k
end GroundTheory.PAdicHodge.TeichLift
