-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dOp_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:01.544175+00:00
-- url     : https://prove2.me/submissions/19e2de23-b592-4717-8167-04741f1adaeb

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_Count_Cartan_exists_diag
import Theorems.hex_05.hex_53.Thm_GlobalTheory_Count_Cartan_hs_diag
import Theorems.hex_f6.hex_90.Thm_GlobalTheory_Count_Cartan_rank_le_rkR
import Theorems.hex_43.hex_ef.Thm_GlobalTheory_Count_Cartan_exists_neg_eig
import Theorems.hex_95.hex_51.Thm_GlobalTheory_Count_Cartan_dOp_polar
import Theorems.hex_f7.hex_14.Thm_Formalism_REAL_hermitian_of_mem_hermitian_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution (hn : 1 ≤ n) {ε : Fin n → Bool} {k X : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ) (hP : inP ε X) :
    0 ≤ dOp (k * NormedSpace.exp X) ∧
      Real.sqrt 2 * dOp (k * NormedSpace.exp X) ≤ Real.sqrt (hs X) ∧
      Real.sqrt (hs X) ≤ Real.sqrt (2 * rkR ε) * dOp (k * NormedSpace.exp X) := by
  classical
  have hX : X.IsHermitian := hermitian_of_mem_hermitian_part hP
  obtain ⟨j, hdj, hj⟩ := dOp_polar hn hk hX
  rw [hdj]
  obtain ⟨j', hj'⟩ := exists_neg_eig hP hX j
  have habs : ∀ i, -hX.eigenvalues j ≤ hX.eigenvalues i ∧ hX.eigenvalues i ≤ hX.eigenvalues j := by
    intro i
    obtain ⟨i', hi'⟩ := exists_neg_eig hP hX i
    have := hj i'
    exact ⟨by linarith, hj i⟩
  have h0 : 0 ≤ hX.eigenvalues j := by have := hj j'; linarith
  obtain ⟨U, hU, hU', hXU⟩ := exists_diag hX
  have hhs : hs X = ∑ i, hX.eigenvalues i ^ 2 := by
    conv_lhs => rw [hXU]
    exact hs_diag hU _
  refine ⟨h0, ?_, ?_⟩
  · rw [hhs]
    rcases eq_or_lt_of_le h0 with h00 | hpos
    · rw [← h00, mul_zero]; exact Real.sqrt_nonneg _
    · have hne : j' ≠ j := by
        intro h; rw [h] at hj'; linarith
      have hsum : 2 * hX.eigenvalues j ^ 2 ≤ ∑ i, hX.eigenvalues i ^ 2 := by
        have hsub : ({j, j'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => hX.eigenvalues i ^ 2) hsub
          (fun i _ _ => sq_nonneg _)
        rw [Finset.sum_pair hne.symm, hj'] at this
        nlinarith
      calc Real.sqrt 2 * hX.eigenvalues j = Real.sqrt (2 * hX.eigenvalues j ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h0]
        _ ≤ Real.sqrt (∑ i, hX.eigenvalues i ^ 2) := Real.sqrt_le_sqrt hsum
  · rw [hhs]
    have hcard : (Finset.univ.filter fun i => hX.eigenvalues i ≠ 0).card ≤ 2 * rkR ε := by
      have := hX.rank_eq_card_non_zero_eigs
      rw [Fintype.card_subtype] at this
      rw [← this]
      exact rank_le_rkR hP
    have hsum : ∑ i, hX.eigenvalues i ^ 2 ≤ (2 * (rkR ε : ℝ)) * hX.eigenvalues j ^ 2 := by
      calc ∑ i, hX.eigenvalues i ^ 2
          ≤ ∑ i, (if hX.eigenvalues i ≠ 0 then hX.eigenvalues j ^ 2 else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · have := habs i; nlinarith
            · push Not at hi; rw [hi]; norm_num
        _ = ((Finset.univ.filter fun i => hX.eigenvalues i ≠ 0).card : ℝ) * hX.eigenvalues j ^ 2 := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul, add_zero]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact_mod_cast hcard
    calc Real.sqrt (∑ i, hX.eigenvalues i ^ 2)
        ≤ Real.sqrt ((2 * (rkR ε : ℝ)) * hX.eigenvalues j ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (2 * rkR ε) * hX.eigenvalues j := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h0]
end GlobalTheory.Count.Cartan
