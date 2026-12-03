-- Prove2me | solution 1 for HKOT23.actual_trace_moment_expansion
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:15.505779+00:00
-- url     : https://prove2.me/submissions/9e1710d1-6a22-4dae-a2f1-28b8207077df

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_c1.hex_44.Thm_HKOT23_measuredPair_column_moment
import Theorems.hex_67.hex_69.Thm_HKOT23_ordered_sum_power
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23







theorem measuredBatchLaw_probability {d : ℕ} (m : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) : IsProbabilityMeasure (measuredBatchLaw m μ u) := by
  letI := measuredPairLaw_probability μ u hu
  unfold measuredBatchLaw
  infer_instance

end HKOT23

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23



theorem measuredColumnMonomial_continuous {d k : ℕ} (rows cols : Fin k → Fin d) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  simp only [columnMonomial,columnProjector,Matrix.vecMulVec,Matrix.of_apply]
  exact continuous_finsetProd _ (fun q _ => (he _ _).mul (he _ _).star)

/-- Eq. (105) uses independent measured pairs, not unitaries with outcomes
chosen independently of the unknown state. This is its actual product-law
factorization. -/
theorem measuredBatch_moment_factorization {d m : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (F : Fin m → (Matrix.unitaryGroup (Fin d) ℂ × Fin d) → ℂ) :
    (∫ z, ∏ t, F t (z t) ∂measuredBatchLaw m μ u) =
      ∏ t, ∫ z, F t z ∂measuredPairLaw μ u := by
  letI := measuredPairLaw_probability μ u hu
  exact integral_fintype_prod_eq_prod F



end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23



theorem ordered_scalar_product {R : Type*} [Semiring R] [Algebra ℂ R]
    (k : ℕ) (c : Fin k → ℂ) (B : Fin k → R) :
    (List.ofFn (fun q => c q • B q)).prod =
      (∏ q, c q) • (List.ofFn B).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,
      ih (fun q => c q.succ) (fun q => B q.succ)]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (∏ q : Fin k, c q.succ) (c 0)]

/-- Trace monomial expansion in Eq. (104), retaining the order of the fixed
matrix factors. Bounds on the fixed trace coefficients are a separate lemma. -/
theorem ordered_trace_monomial_expansion {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] (c : I → ℂ) (B : I → Matrix J J ℂ) (k : ℕ) :
    Matrix.trace ((∑ i, c i • B i)^k) =
      ∑ word : Fin k → I, (∏ q, c (word q))*
        Matrix.trace ((List.ofFn (fun q => B (word q))).prod) := by
  rw [ordered_sum_power,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro word _
  rw [ordered_scalar_product,Matrix.trace_smul]
  rfl

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23
open scoped Matrix.Norms.L2Operator



/-- Exact decomposition of |u><u|-L into the terms counted in Eq. (104). -/
theorem estimator_error_term_expansion {d m : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) :
    Matrix.vecMulVec u.ofLp (star u.ofLp)-linearEstimate V J =
      ∑ i : ErrorTerm d m, errorCoefficient V J i • errorFixedMatrix u i := by
  classical
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,errorCoefficient,errorFixedMatrix,
    one_smul,Finset.univ_unique,Finset.sum_singleton]
  rw [Matrix.sum_single_one]
  simp_rw [Matrix.smul_single,smul_eq_mul,mul_one,Matrix.sum_sum_single]
  unfold linearEstimate
  ext a b
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.of_apply,Complex.real_smul,smul_eq_mul,← Finset.mul_sum]
  ring

/-- Appendix C's trace expansion, with exactly (d+1+m*d^2)^k ordered words. -/
theorem estimator_error_trace_expansion {d m : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) (k : ℕ) :
    Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-linearEstimate V J)^k) =
      ∑ word : Fin k → ErrorTerm d m, (∏ q, errorCoefficient V J (word q))*
        Matrix.trace ((List.ofFn (fun q => errorFixedMatrix u (word q))).prod) := by
  rw [estimator_error_term_expansion,ordered_trace_monomial_expansion]









theorem errorCoefficient_factor {d m : ℕ}
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d)
    (i : ErrorTerm d m) : errorCoefficient V J i=errorScale i*errorColumnFactor V J i := by
  cases i with
  | inl a => simp [errorCoefficient,errorScale,errorColumnFactor]
  | inr i => cases i <;> simp [errorCoefficient,errorScale,errorColumnFactor]

theorem estimator_error_trace_scaled_expansion {d m : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) (k : ℕ) :
    Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-linearEstimate V J)^k) =
      ∑ word : Fin k → ErrorTerm d m, errorWordCoefficient u word *
        ∏ q, errorColumnFactor V J (word q) := by
  rw [estimator_error_trace_expansion]
  apply Finset.sum_congr rfl
  intro word _
  simp only [errorCoefficient_factor,Finset.prod_mul_distrib,errorWordCoefficient]
  ring







end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23



theorem errorColumnFactor_group {d m : ℕ} (hd : 0 < d)
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d) (i : ErrorTerm d m) :
    errorColumnFactor V J i = ∏ t : Fin m, if errorOwner i=some t then
      columnProjector (V t) (J t) (errorRow hd i) (errorCol hd i) else 1 := by
  classical
  cases i with
  | inl a => simp [errorColumnFactor,errorOwner]
  | inr i =>
    cases i with
    | inl a => simp [errorColumnFactor,errorOwner]
    | inr z => simp [errorColumnFactor,errorOwner,errorRow,errorCol,eq_comm]

theorem wordTrial_monomial {d m k : ℕ} (hd : 0 < d)
    (word : Fin k → ErrorTerm d m) (t : Fin m)
    (V : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    (∏ q ∈ wordTrialPositions word t,
      columnProjector V j (errorRow hd (word q)) (errorCol hd (word q))) =
      columnMonomial V j (wordTrialRows hd word t) (wordTrialCols hd word t) := by
  classical
  unfold columnMonomial wordTrialRows wordTrialCols
  rw [← ((wordTrialPositions word t).equivFin).prod_comp
    (fun q => columnProjector V j
      (errorRow hd (word (((wordTrialPositions word t).equivFin).symm q).val))
      (errorCol hd (word (((wordTrialPositions word t).equivFin).symm q).val)))]
  simp only [Equiv.symm_apply_apply,Finset.prod_coe_sort_eq_attach]
  exact (Finset.prod_attach (wordTrialPositions word t)
    (fun q => columnProjector V j (errorRow hd (word q)) (errorCol hd (word q)))).symm

theorem word_columns_group_by_trial {d m k : ℕ} (hd : 0 < d)
    (word : Fin k → ErrorTerm d m) (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) :
    (∏ q, errorColumnFactor V J (word q)) =
      ∏ t : Fin m, columnMonomial (V t) (J t)
        (wordTrialRows hd word t) (wordTrialCols hd word t) := by
  classical
  simp_rw [errorColumnFactor_group hd]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [← wordTrial_monomial hd word t]
  exact (Finset.prod_filter _ _).symm

end HKOT23

end
set_option autoImplicit false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d m : ℕ} (hd : 0 < d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (k : ℕ) :
    (∫ z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (z t).1.val) (fun t => (z t).2))^k) ∂HKOT23.measuredBatchLaw m μ u) =
      ∑ w : Fin k → HKOT23.ErrorTerm d m, HKOT23.errorWordCoefficient u w * ∏ t : Fin m,
        averagedBornMoment μ u (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t) := by
  classical
  letI := HKOT23.measuredPairLaw_probability μ u hu
  letI := HKOT23.measuredBatchLaw_probability m μ u hu
  have hint (w : Fin k → HKOT23.ErrorTerm d m) : Integrable
      (fun z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
        HKOT23.errorWordCoefficient u w * ∏ t : Fin m,
          columnMonomial (z t).1.val (z t).2 (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t))
      (HKOT23.measuredBatchLaw m μ u) := by
    have hfields (t : Fin m) : Integrable
        (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
          columnMonomial z.1.val z.2 (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t))
        (HKOT23.measuredPairLaw μ u) :=
      (HKOT23.measuredColumnMonomial_continuous (HKOT23.wordTrialRows hd w t)
        (HKOT23.wordTrialCols hd w t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (Integrable.fintype_prod hfields).const_mul _
  calc
    _ = ∫ z, ∑ w : Fin k → HKOT23.ErrorTerm d m, HKOT23.errorWordCoefficient u w * ∏ t : Fin m,
        columnMonomial (z t).1.val (z t).2 (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t)
        ∂HKOT23.measuredBatchLaw m μ u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      dsimp only
      rw [HKOT23.estimator_error_trace_scaled_expansion]
      apply Finset.sum_congr rfl
      intro w _
      rw [HKOT23.word_columns_group_by_trial hd]
    _ = ∑ w : Fin k → HKOT23.ErrorTerm d m, ∫ z,
        HKOT23.errorWordCoefficient u w * ∏ t : Fin m,
          columnMonomial (z t).1.val (z t).2 (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t)
        ∂HKOT23.measuredBatchLaw m μ u := integral_finset_sum _ (fun w _ => hint w)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [integral_const_mul,HKOT23.measuredBatch_moment_factorization μ u hu
        (fun t z => columnMonomial z.1.val z.2 (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t))]
      simp_rw [HKOT23.measuredPair_column_moment μ u]
