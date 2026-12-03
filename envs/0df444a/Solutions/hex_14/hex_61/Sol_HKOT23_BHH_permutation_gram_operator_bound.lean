-- Prove2me | solution 1 for HKOT23.BHH.permutation_gram_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:20.582096+00:00
-- url     : https://prove2.me/submissions/d4d17caa-33a0-4fa6-b316-e4aeeb4e063a

import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_24.hex_8a.Thm_HKOT23_BHH_hermitian_operatorNorm_le_row_sum
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_27.hex_90.Thm_HKOT23_BHH_rising_factorial_ratio_bound
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)



theorem permutationGramMatrix_isHermitian (d r : ℕ) :
    (permutationGramMatrix d r).IsHermitian := by
  ext σ π
  change star (inner ℂ (permutationVector d r π) (permutationVector d r σ))=
    inner ℂ (permutationVector d r σ) (permutationVector d r π)
  exact inner_conj_symm _ _



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)





/-- BHH16 (59)--(61): the trace of the permutation sum is the rising
factorial. The local proof counts invariant words under permutation
insertion and does not depend on the imported Haar frame certificate.
The Haar-basis argument is retained for compatibility with existing callers. -/
theorem trace_permutation_sum {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (∑ π : Equiv.Perm (Fin r), Matrix.trace (permutationOp d r π))=
      ((∏ j : Fin r, ((d:ℝ)+(j:ℕ)) : ℝ) : ℂ) := by
  exact HKOT23.PermutationTrace.trace_permutation_sum_local d r

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)





theorem permutationOp_transpose (d r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (permutationOp d r σ).transpose=permutationOp d r σ⁻¹ := by
  classical
  ext i j
  have he : j=i ∘ σ.symm ↔ i=j ∘ σ := by
    constructor
    · intro h
      funext q
      simpa only [Function.comp_apply,σ.symm_apply_apply] using (congrFun h (σ q)).symm
    · intro h
      funext q
      simpa only [Function.comp_apply,σ.apply_symm_apply] using (congrFun h (σ.symm q)).symm
  simp only [permutationOp,Matrix.transpose_apply,Equiv.Perm.inv_def,Equiv.symm_symm,he]

/-- The permutation-trace row sum is independent of its fixed row, exactly
as in the group-translation step of BHH16 (59). -/
theorem translated_trace_permutation_sum {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (∑ π : Equiv.Perm (Fin r), Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose))=
        ((∏ j : Fin r,((d:ℝ)+((j:ℕ):ℝ)) : ℝ) : ℂ) := by
  simp_rw [permutationOp_transpose,← permutationOp_mul]
  calc
    _ = ∑ π : Equiv.Perm (Fin r),Matrix.trace (permutationOp d r π) :=
      Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun π => Matrix.trace (permutationOp d r π))
    _ = _ := trace_permutation_sum hd H r

/-- The normalized trace bound in BHH16 (61), before identifying it with
the Gram row of the permutation vectors. It includes the printed constant. -/
theorem normalized_permutation_trace_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ d) :
    (∑ π : Equiv.Perm (Fin r), (Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose)).re)/(d:ℝ)^r ≤ 1+(r:ℝ)^2/d := by
  have ht : (∑ π : Equiv.Perm (Fin r), (Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose)).re)=
      ∏ j : Fin r,((d:ℝ)+((j:ℕ):ℝ)) := by
    simpa only [Complex.re_sum,Complex.ofReal_re] using
      congrArg Complex.re (translated_trace_permutation_sum hd H r σ)
  rw [ht]
  exact rising_factorial_ratio_bound d (by exact_mod_cast hd) r hr

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)









theorem permutation_trace_pair_nonneg (d r : ℕ) (π σ : Equiv.Perm (Fin r)) :
    0 ≤ Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by
  classical
  have hp (τ : Equiv.Perm (Fin r)) (i j : Fin r → Fin d) : 0 ≤ permutationOp d r τ i j := by
    simp only [permutationOp]
    split_ifs <;> norm_num
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hp π i j) (hp σ i j)))

theorem permutationVector_inner_norm {d : ℕ} (hd : 0 < d) (r : ℕ) (σ π : Equiv.Perm (Fin r)) :
    ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖=
      (Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)).re/(d:ℝ)^r := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hnorm : ‖Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)‖=
      (Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)).re := by
    have he := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (permutation_trace_pair_nonneg d r π σ))
    simpa only [Complex.ofReal_re] using he.symm
  rw [permutationVector_inner hd,norm_smul,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (pow_pos hdR r)),hnorm]
  ring



/-- The normalized permutation-vector Gram row bound from BHH16 (54),
in global dimension d. Setting d to the chain dimension gives (61).
The explicit Haar basis only supplies the already proved frame identity. -/
theorem permutation_gram_row_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ d) :
    (∑ π : Equiv.Perm (Fin r), ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖) ≤
      1+(r:ℝ)^2/d := by
  simp_rw [permutationVector_inner_norm hd]
  rw [← Finset.sum_div]
  exact normalized_permutation_trace_bound hd H r σ hr

theorem permutation_gram_off_diagonal_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ d) :
    (∑ π ∈ Finset.univ.erase σ, ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖) ≤
      (r:ℝ)^2/d := by
  classical
  have hdiag : ‖inner ℂ (permutationVector d r σ) (permutationVector d r σ)‖=1 := by
    rw [inner_self_eq_norm_sq_to_K,permutationVector_norm_one hd]
    norm_num
  have hs := Finset.sum_erase_add Finset.univ
    (fun π => ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖) (Finset.mem_univ σ)
  have hrow := permutation_gram_row_bound hd H r σ hr
  rw [hdiag] at hs
  linarith

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (hr : (r:ℝ)^2 ≤ d) :
    ‖HKOT23.BHH.permutationGramMatrix d r-1‖ ≤ (r:ℝ)^2/d := by
  classical
  apply HKOT23.BHH.hermitian_operatorNorm_le_row_sum _
    ((HKOT23.BHH.permutationGramMatrix_isHermitian d r).sub Matrix.isHermitian_one) _ (by positivity)
  intro σ
  have heach (π : Equiv.Perm (Fin r)) :
      ‖(HKOT23.BHH.permutationGramMatrix d r-1) σ π‖=
        if π=σ then 0 else ‖inner ℂ (HKOT23.BHH.permutationVector d r σ) (HKOT23.BHH.permutationVector d r π)‖ := by
    by_cases h : π=σ
    · subst π
      simp [HKOT23.BHH.permutationGramMatrix,Matrix.one_apply,inner_self_eq_norm_sq_to_K,
        HKOT23.BHH.permutationVector_norm_one hd]
    · simp [HKOT23.BHH.permutationGramMatrix,Matrix.one_apply,h,Ne.symm h]
  have hdiag : ‖(HKOT23.BHH.permutationGramMatrix d r-1) σ σ‖=0 := by simpa using heach σ
  have hs := Finset.sum_erase_add Finset.univ
    (fun π => ‖(HKOT23.BHH.permutationGramMatrix d r-1) σ π‖) (Finset.mem_univ σ)
  rw [hdiag,add_zero] at hs
  have herase : (∑ π ∈ Finset.univ.erase σ,‖(HKOT23.BHH.permutationGramMatrix d r-1) σ π‖)=
      ∑ π ∈ Finset.univ.erase σ,‖inner ℂ (HKOT23.BHH.permutationVector d r σ) (HKOT23.BHH.permutationVector d r π)‖ := by
    apply Finset.sum_congr rfl
    intro π hπ
    rw [heach,if_neg (Finset.mem_erase.mp hπ).1]
  rw [← hs,herase]
  exact HKOT23.BHH.permutation_gram_off_diagonal_bound hd H r σ hr
