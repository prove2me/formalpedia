-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.exists_capPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:08:29.718576+00:00
-- url     : https://prove2.me/submissions/29739ff7-cd2a-44e2-821b-c190db25ea0a

import Mathlib
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_03.hex_be.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapPoly
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_09.hex_58.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_coeff_qdetPoly_top
import Theorems.hex_78.hex_96.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_apply
import Theorems.hex_79.hex_1b.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_qdetPoly
import Theorems.hex_fc.hex_ab.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_natDegree_qdetPoly_le
import Theorems.hex_bf.hex_34.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_prod_linear
import Theorems.hex_a9.hex_53.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_sum_fin_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GroundTheory.BlockD.FourierDecayAlt.GaugeExists
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A) (ℓ : A →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.coeff n = ℓ 1 ∧ (∀ m, m + 1 = n → p.coeff m = ℓ (∑ i, F i i)) ∧
      ∀ u, p.eval u = ℓ (Formalism.REAL.qdet F (u + ((n : ℂ) - 1) / 2)) := by
  obtain ⟨-, htop, hsub⟩ := prod_linear n fun k => F k k - algebraMap ℂ A ((k : ℕ) : ℂ)
  have hN : (qdetPoly F).coeff n = 1 := by rw [coeff_qdetPoly_top F n (by omega), htop]
  refine ⟨∑ j ∈ Finset.range (n + 1), C (ℓ ((qdetPoly F).coeff j)) * (X + C (((n : ℂ) - 1) / 2)) ^ j, ?_, ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow_X_add_C]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, hN]
    · simp [coeff_X_add_C_pow]
    · intro j hj
      rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)]
      simp
  · rintro m rfl
    have h1 : (qdetPoly F).coeff m = ∑ i, F i i - (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - 1) / 2) • 1 := by
      rw [coeff_qdetPoly_top F m le_rfl, hsub m rfl, Finset.sum_sub_distrib, ← map_sum, sum_fin_cast,
        Algebra.algebraMap_eq_smul_one]
    rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero, hN, h1]
    · rw [coeff_C_mul, coeff_C_mul]
      simp only [coeff_X_add_C_pow, map_sub, map_smul, smul_eq_mul, Nat.sub_self, Nat.choose_self,
        Nat.add_sub_cancel_left, Nat.choose_succ_self_right]
      push_cast
      ring
    · intro j hj
      rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)]
      simp
  · intro u
    rw [← evU_qdetPoly, evU_apply, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_qdetPoly_le F)), map_sum,
      eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
    simp [mul_comm]
end UpperTheory.ConvolutionTheory.BW
