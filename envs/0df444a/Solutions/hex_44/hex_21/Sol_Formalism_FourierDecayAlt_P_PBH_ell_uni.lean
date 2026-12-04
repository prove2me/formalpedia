-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.ell_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:52.512156+00:00
-- url     : https://prove2.me/submissions/c70efdc6-81e1-4757-be35-6e437d6099c9

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Theorems.hex_02.hex_2b.Thm_Formalism_FourierDecayAlt_P_PBH_eX
import Theorems.hex_6c.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBH_eV
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

private theorem blk3_unipotent_apply_superdiag_eq_zero {n ρ' : ℕ} (A12 : Matrix (Fin n) (Fin (2 * ρ' + k + 1)) ℂ) (A13 : Matrix (Fin n) (Fin n) ℂ)
    (A23 : Matrix (Fin (2 * ρ' + k + 1)) (Fin n) ℂ) (p q : Fin (2 * (n + ρ') + k + 1))
    (hq : q.val = p.val + 1) (hqr : q.val < n + ρ') (hpn : p.val + 1 ≠ n) :
    U.blk3 1 A12 A13 0 1 A23 0 0 1 p q = 0 := by
  by_cases hqn : q.val < n
  · have hp : p.val < n := by omega
    rw [← eX q hqn, ← eX p hp, Ux3.block3_apply]
    (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
    exact Matrix.one_apply_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
  · have hp1 : n ≤ p.val := by omega
    have hp2 : p.val < n + (2 * ρ' + k + 1) := by omega
    have hq1 : n ≤ q.val := by omega
    have hq2 : q.val < n + (2 * ρ' + k + 1) := by omega
    rw [← eV q hq1 hq2, ← eV p hp1 hp2, Ux3.block3_apply]
    (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
    exact Matrix.one_apply_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
private theorem blk3_mulVec_eB_inr_eq_zero_of_inWb {n ρ' : ℕ} (A12 : Matrix (Fin n) (Fin (2 * ρ' + k + 1)) ℂ) (A13 : Matrix (Fin n) (Fin n) ℂ)
    (A23 : Matrix (Fin (2 * ρ' + k + 1)) (Fin n) ℂ) (z : Fin (2 * (n + ρ') + k + 1) → ℂ) (hz : inWb k (n + ρ') z)
    (v : Fin (2 * ρ' + k + 1)) (hv : v.val < ρ') :
    (U.blk3 1 A12 A13 0 1 A23 0 0 1 *ᵥ z) (U.eB k n ρ' (Sum.inl (Sum.inr v))) = 0 := by
  unfold Formalism.QuantumDeterminants.inWb at hz
  have hS : ∀ b : Fin n, z (U.eB k n ρ' (Sum.inr b)) = 0 := fun b =>
    hz _ (Or.inr (by simp [U.eB] <;> omega))
  simp only [Matrix.mulVec, dotProduct]
  rw [← (U.eB k n ρ').sum_comp]
  simp only [Ux3.block3_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, hS, mul_zero, add_zero, Matrix.one_apply, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hz _ (Or.inl (by simp [U.eB] <;> omega))
private theorem blk3_mulVec_eB_inl_eq_mulVec_lowV {n ρ' : ℕ} (A12 : Matrix (Fin n) (Fin (2 * ρ' + k + 1)) ℂ) (A13 : Matrix (Fin n) (Fin n) ℂ)
    (A23 : Matrix (Fin (2 * ρ' + k + 1)) (Fin n) ℂ) (z : Fin (2 * (n + ρ') + k + 1) → ℂ) (hz : inWb k (n + ρ') z)
    (i : Fin n) :
    (U.blk3 1 A12 A13 0 1 A23 0 0 1 *ᵥ z) (U.eB k n ρ' (Sum.inl (Sum.inl i))) = (A12 *ᵥ U.lowV k n ρ' z) i := by
  unfold Formalism.QuantumDeterminants.inWb at hz
  have hX : ∀ b : Fin n, z (U.eB k n ρ' (Sum.inl (Sum.inl b))) = 0 := fun b =>
    hz _ (Or.inl (by simp [U.eB] <;> omega))
  have hS : ∀ b : Fin n, z (U.eB k n ρ' (Sum.inr b)) = 0 := fun b =>
    hz _ (Or.inr (by simp [U.eB] <;> omega))
  have hV : ∀ v : Fin (2 * ρ' + k + 1), z (U.eB k n ρ' (Sum.inl (Sum.inr v))) = U.lowV k n ρ' z v := fun v => by
    simp only [U.lowV]
    congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [← (U.eB k n ρ').sum_comp]
  simp only [Ux3.block3_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, hX, hS, hV, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section chars
open Dx2.Split
end chars
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {n ρ' : ℕ} (z : Fin (2 * (n + ρ') + k + 1) → ℂ) (hz : inWb k (n + ρ') z)
    (A12 : Matrix (Fin n) (Fin (2 * ρ' + k + 1)) ℂ) (A13 : Matrix (Fin n) (Fin n) ℂ)
    (A23 : Matrix (Fin (2 * ρ' + k + 1)) (Fin n) ℂ) :
    ell k (n + ρ') z (U.blk3 1 A12 A13 0 1 A23 0 0 1) =
      if h : 0 < n then
        (if hρ : 0 < ρ' then A12 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ else (A12 *ᵥ U.lowV k n ρ' z) ⟨n - 1, by omega⟩)
      else 0 := by
  unfold Formalism.QuantumDeterminants.ell
  by_cases hn : 0 < n
  · rw [dif_pos hn]
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin (n + ρ'))]
    · by_cases hρ : 0 < ρ'
      · have hlt : (⟨n - 1, by omega⟩ : Fin (n + ρ')).val + 1 < n + ρ' := by
          show n - 1 + 1 < n + ρ'
          omega
        rw [dif_pos hρ, dif_pos hlt]
        rw [← eX (Formalism.QuantumDeterminants.eI k (n + ρ') ⟨n - 1, by omega⟩) (by show n - 1 < n; omega),
          ← eV (Formalism.QuantumDeterminants.eI k (n + ρ') ⟨(⟨n - 1, by omega⟩ : Fin (n + ρ')).val + 1, hlt⟩)
            (by show n ≤ n - 1 + 1; omega) (by show n - 1 + 1 < n + (2 * ρ' + k + 1); omega),
          Ux3.block3_apply]
        (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        congr <;> simp [Formalism.QuantumDeterminants.eI] <;> omega
      · have hlt : ¬ ((⟨n - 1, by omega⟩ : Fin (n + ρ')).val + 1 < n + ρ') := by
          show ¬ (n - 1 + 1 < n + ρ')
          omega
        rw [dif_neg hρ, dif_neg hlt]
        rw [← eX (Formalism.QuantumDeterminants.eI k (n + ρ') ⟨n - 1, by omega⟩) (by show n - 1 < n; omega)]
        rw [blk3_mulVec_eB_inl_eq_mulVec_lowV A12 A13 A23 z hz]
        rfl
    · intro b _ hb
      have hb' : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
      by_cases h : b.val + 1 < n + ρ'
      · rw [dif_pos h]
        exact blk3_unipotent_apply_superdiag_eq_zero A12 A13 A23 _ _ (by show b.val + 1 = b.val + 1; rfl) h (by show b.val + 1 ≠ n; omega)
      · rw [dif_neg h]
        rw [← eV (Formalism.QuantumDeterminants.eI k (n + ρ') b) (by show n ≤ b.val; omega)
          (by show b.val < n + (2 * ρ' + k + 1); omega)]
        exact blk3_mulVec_eB_inr_eq_zero_of_inWb A12 A13 A23 z hz _ (by show b.val - n < ρ'; omega)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hn]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : b.val + 1 < n + ρ'
    · rw [dif_pos h]
      exact blk3_unipotent_apply_superdiag_eq_zero A12 A13 A23 _ _ (by show b.val + 1 = b.val + 1; rfl) h (by show b.val + 1 ≠ n; omega)
    · rw [dif_neg h]
      rw [← eV (Formalism.QuantumDeterminants.eI k (n + ρ') b) (by show n ≤ b.val; omega)
        (by show b.val < n + (2 * ρ' + k + 1); omega)]
      exact blk3_mulVec_eB_inr_eq_zero_of_inWb A12 A13 A23 z hz _ (by show b.val - n < ρ'; omega)
end Formalism.FourierDecayAlt.P.PBH
