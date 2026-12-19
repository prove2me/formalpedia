-- Prove2me | solution 1 for CVQKD.Security.joint_distance_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:15.136638+00:00
-- url     : https://prove2.me/submissions/160ddc9c-2d75-4655-83c0-a57b2d6fe1c1

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section

section
/-! Actual finite classical key blocks with arbitrary retained quantum data.
The copying operation is only an ideal comparison, never Alice's implementation.
The norm is the existing unhalved Hermitian trace norm. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {K E : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem bobMarginal_eq_diagonal_add (ρ : K × K → HermitianTC E) (b : K) :
    bobMarginal ρ b = ρ (b,b) + offColumn ρ b := by
  have h : (∑ a, ρ (a,b)) =
      (∑ a, if a = b then ρ (a,b) else 0) +
        (∑ a, if a = b then 0 else ρ (a,b)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, bobMarginal, offColumn] using h

omit [CompleteSpace E] in
private theorem offColumn_positive (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) (b : K) : Positive (offColumn ρ b) := by
  unfold offColumn Positive
  rw [map_sum]
  apply ContinuousLinearMap.isPositive_sum
  intro a _
  split_ifs
  · exact ContinuousLinearMap.isPositive_zero
  · exact hρ (a,b)

/-- Half the actual finite-block norm of replacing Alice by Bob is exactly
the unequal-key probability. Neither normalisation nor finite Eve is assumed. -/
private theorem copy_distance_eq_mismatch (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (copyKey (bobMarginal ρ))‖ =
      mismatchMass ρ := by
  have hterm (a b : K) :
      ‖ρ (a,b) - copyKey (bobMarginal ρ) (a,b)‖ =
        (if a = b then realTrace (offColumn ρ b) else 0) +
          (if a = b then 0 else realTrace (ρ (a,b))) := by
    by_cases hab : a = b
    · subst a
      rw [copyKey, if_pos rfl, bobMarginal_eq_diagonal_add]
      simp only [sub_add_cancel_left, norm_neg, ite_true, add_zero]
      exact (offColumn_positive ρ hρ b).traceNorm_eq
    · simp only [copyKey, hab, if_false, sub_zero, zero_add]
      exact (hρ (a,b)).traceNorm_eq
  rw [← diagonalAssembly_sub, diagonalAssembly_norm, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    offColumn_trace, ← two_mul, ← Finset.mul_sum]
  unfold mismatchMass
  ring
end CVQKD.Security
end

/-! Actual finite classical key blocks with arbitrary retained quantum data.
The copying operation is only an ideal comparison, never Alice's implementation.
The norm is the existing unhalved Hermitian trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {K E : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ ≤
      mismatchMass ρ + keyDefect (bobMarginal ρ) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly ρ)
    (diagonalAssembly (copyKey (bobMarginal ρ))) (diagonalAssembly (correlatedIdeal ρ))
  have hc := copy_distance_eq_mismatch ρ hρ
  have hs : (1 / 2 : ℝ) *
      ‖diagonalAssembly (copyKey (bobMarginal ρ)) - diagonalAssembly (correlatedIdeal ρ)‖ =
      keyDefect (bobMarginal ρ) := by
    rw [correlatedIdeal, copyKey_distance, keyDefect_eq_distance]
  linarith
