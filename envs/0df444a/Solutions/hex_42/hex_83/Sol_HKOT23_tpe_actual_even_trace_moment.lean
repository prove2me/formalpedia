-- Prove2me | solution 1 for HKOT23.tpe_actual_even_trace_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:26:00.680206+00:00
-- url     : https://prove2.me/submissions/444fb056-e767-4f00-96ff-1c56011cac26

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_04.hex_ef.Thm_HKOT23_GKKT_uniform_even_trace_moment
import Theorems.hex_16.hex_19.Thm_HKOT23_actual_trace_moment_expansion
import Theorems.hex_65.hex_5e.Thm_HKOT23_fixed_word_trace_norm_le_one
import Theorems.hex_e1.hex_7d.Thm_HKOT23_haar_reference_even_trace_moment_eq
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_c1.hex_44.Thm_HKOT23_measuredPair_column_moment
import Theorems.hex_41.hex_9a.Thm_HKOT23_monomial_sum_replacement
import Theorems.hex_86.hex_47.Thm_HKOT23_tpe_born_contraction
import Theorems.hex_77.hex_2b.Thm_HKOT23_tpe_born_integrand
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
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





end HKOT23

end
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm

theorem unitary_column_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (i : I) :
    (∑ j, Complex.normSq (U j i))=1 := by
  have he := unitary_born_sum U hU (ket i) (by simp [ket])
  simpa [ket, Matrix.mulVec, dotProduct] using he













end HKOT23.PureTomography

end
section
set_option autoImplicit false

namespace HKOT23









theorem unitary_entry_norm_le_one {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) : ‖V i j‖ ≤ 1 := by
  have hsum := PureTomography.unitary_column_sum V hV j
  have hsingle : Complex.normSq (V i j) ≤ ∑ k, Complex.normSq (V k j) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (V k j)) (Finset.mem_univ i)
  rw [hsum,Complex.normSq_eq_norm_sq] at hsingle
  nlinarith [norm_nonneg (V i j)]

/-- Every V-entry in the terminology of C.1 has magnitude at most one. -/
theorem columnProjector_entry_norm_le_one {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i k j : Fin d) : ‖columnProjector V j i k‖ ≤ 1 := by
  simp only [columnProjector,Matrix.vecMulVec,Matrix.of_apply,norm_mul,norm_star]
  exact (mul_le_mul (unitary_entry_norm_le_one V hV i j)
    (unitary_entry_norm_le_one V hV k j) (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23









theorem averagedBornMoment_eq_contraction {d k : ℕ}
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hμ : MeasureTheory.Integrable (unitaryMomentMap d k) μ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    averagedBornMoment μ u rows cols =
      inner ℂ (tpeBornTest u rows cols) (averagedMoment d k μ (tpeColumnInput d k)) := by
  let X := tpeColumnInput d k
  let Y := tpeBornTest u rows cols
  have heval := (ContinuousLinearMap.apply ℂ
    (EuclideanSpace ℂ (MomentIndex d k)) X).integrable_comp hμ
  calc
    _ = ∫ U, inner ℂ Y (unitaryMomentMap d k U X) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun U => (tpe_born_integrand
        (U : Matrix (Fin d) (Fin d) ℂ) u rows cols).symm)
    _ = inner ℂ Y (∫ U, unitaryMomentMap d k U X ∂μ) :=
      (innerSL ℂ Y).integral_comp_comm heval
    _ = _ := by rw [averagedMoment,ContinuousLinearMap.integral_apply hμ X]

/-- Exactly the sqrt(d)*lambda replacement estimate after HKOT23 Eq. (111),
for arbitrary integrable ensembles, including a Haar reference ensemble. -/
theorem averagedBornMoment_tpe_bound {d k : ℕ}
    (μ ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hμ : MeasureTheory.Integrable (unitaryMomentMap d k) μ)
    (hν : MeasureTheory.Integrable (unitaryMomentMap d k) ν)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (lam : ℝ) (hlam : ‖averagedMoment d k μ-averagedMoment d k ν‖ ≤ lam) :
    ‖averagedBornMoment μ u rows cols-averagedBornMoment ν u rows cols‖ ≤
      Real.sqrt d*lam := by
  rw [averagedBornMoment_eq_contraction μ hμ,averagedBornMoment_eq_contraction ν hν,
    ← inner_sub_right,← ContinuousLinearMap.sub_apply]
  exact tpe_born_contraction u hu rows cols _ _ lam hlam



theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- No extra integrability premises are needed for probability ensembles. -/
theorem probability_ensembles_tpe_born_bound {d k : ℕ}
    (μ ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (lam : ℝ) (hlam : ‖averagedMoment d k μ-averagedMoment d k ν‖ ≤ lam) :
    ‖averagedBornMoment μ u rows cols-averagedBornMoment ν u rows cols‖ ≤
      Real.sqrt d*lam :=
  averagedBornMoment_tpe_bound μ ν (unitaryMomentMap_integrable d k μ)
    (unitaryMomentMap_integrable d k ν) u hu rows cols lam hlam

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23
open scoped Matrix.Norms.L2Operator

theorem errorTerm_card (d m : ℕ) : Fintype.card (ErrorTerm d m)=d+1+m*d^2 := by
  simp only [ErrorTerm,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  ring

















theorem errorScale_norm_le_one {d m : ℕ} (hm : d+1 ≤ m) (i : ErrorTerm d m) :
    ‖errorScale i‖ ≤ 1 := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc0 : 0 ≤ ((d:ℝ)+1)/(m:ℝ) := by positivity
  have hc : ((d:ℝ)+1)/(m:ℝ) ≤ 1 := (div_le_one hmpos).mpr (by exact_mod_cast hm)
  cases i with
  | inl a => simp [errorScale]
  | inr i =>
    cases i with
    | inl a => simp [errorScale]
    | inr z => simpa only [errorScale,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc0] using hc

theorem errorWordCoefficient_norm_le_one {d m k : ℕ} (hd : 0 < d) (hm : d+1 ≤ m)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (word : Fin (k+1) → ErrorTerm d m) :
    ‖errorWordCoefficient u word‖ ≤ 1 := by
  rw [errorWordCoefficient,norm_mul,norm_prod]
  have hp : (∏ q, ‖errorScale (word q)‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun q _ => errorScale_norm_le_one hm (word q))
  exact (mul_le_mul hp (fixed_word_trace_norm_le_one hd u hu word)
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- Algebraic replacement estimate (107) for the independent per-trial
moment factors. Identifying those factors with the actual joint law is a
separate independence and integration obligation. -/
theorem error_word_moment_replacement {d m k : ℕ} (hd : 0 < d) (hm : d+1 ≤ m)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (f g : (Fin (k+1) → ErrorTerm d m) → Fin m → ℂ) (η : ℝ)
    (hf : ∀ w t, ‖f w t‖ ≤ 1) (hg : ∀ w t, ‖g w t‖ ≤ 1)
    (herror : ∀ w t, ‖f w t-g w t‖ ≤ η) :
    ‖(∑ w, errorWordCoefficient u w*∏ t, f w t)-
      ∑ w, errorWordCoefficient u w*∏ t, g w t‖ ≤
        ((d+1+m*d^2:ℕ):ℝ)^(k+1)*(m:ℝ)*η := by
  have he := monomial_sum_replacement Finset.univ Finset.univ
    (errorWordCoefficient u) f g η
    (fun w _ => errorWordCoefficient_norm_le_one hd hm u hu w)
    (fun w _ t _ => hf w t) (fun w _ t _ => hg w t) (fun w _ t _ => herror w t)
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,errorTerm_card,
    Nat.cast_pow,mul_assoc] using he

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23

theorem wordTrialPositions_card_le {d m k : ℕ} (word : Fin k → ErrorTerm d m) (t : Fin m) :
    (wordTrialPositions word t).card ≤ k := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin k))







end HKOT23

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

theorem columnMonomial_norm_le_one {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) (rows cols : Fin k → Fin d) :
    ‖columnMonomial V j rows cols‖ ≤ 1 := by
  rw [columnMonomial,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun q _ => columnProjector_entry_norm_le_one V hV (rows q) (cols q) j)

theorem averagedBornMoment_norm_le_one {d k : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d) :
    ‖averagedBornMoment μ u rows cols‖ ≤ 1 := by
  letI := measuredPairLaw_probability μ u hu
  rw [← measuredPair_column_moment μ u rows cols]
  have hi := (measuredColumnMonomial_continuous rows cols).integrable_of_hasCompactSupport
    (μ := measuredPairLaw μ u) (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ z, ‖columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols‖
        ∂measuredPairLaw μ u := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (1:ℝ) ∂measuredPairLaw μ u := integral_mono hi.norm (integrable_const 1)
      (fun z => columnMonomial_norm_le_one _ z.1.property z.2 rows cols)
    _ = 1 := by simp



/-- Appendix C Eq. (107) for the actual tomography experiments. The only
approximation premise is a TPE norm certificate at the required orders. -/
theorem actual_trace_moment_replacement {d m k : ℕ} (hd : 0 < d) (hm : d+1 ≤ m)
    (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (lam : ℝ)
    (hTPE : ∀ s : ℕ, s ≤ k+1 → ‖averagedMoment d s μ-averagedMoment d s ν‖ ≤ lam) :
    ‖(∫ z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
        Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
          linearEstimate (fun t => (z t).1.val) (fun t => (z t).2))^(k+1)) ∂measuredBatchLaw m μ u)-
      ∫ z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
        Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
          linearEstimate (fun t => (z t).1.val) (fun t => (z t).2))^(k+1)) ∂measuredBatchLaw m ν u‖ ≤
      ((d+1+m*d^2:ℕ):ℝ)^(k+1)*(m:ℝ)*(Real.sqrt d*lam) := by
  rw [actual_trace_moment_expansion hd μ u hu,actual_trace_moment_expansion hd ν u hu]
  apply error_word_moment_replacement hd hm u hu
  · intro w t
    exact averagedBornMoment_norm_le_one μ u hu _ _
  · intro w t
    exact averagedBornMoment_norm_le_one ν u hu _ _
  · intro w t
    exact probability_ensembles_tpe_born_bound μ ν u hu _ _ lam
      (hTPE _ (wordTrialPositions_card_le w t))

end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23

/-- Mapping measured pairs to their selected columns identifies the two
source presentations of the linear estimator, for every positive sample count. -/
theorem prelim_selected_columns {d m : ℕ} (hm : 0 < m)
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d) :
    IncoherentPurity.Adaptive.prelim (fun t i => V t i (J t))=linearEstimate V J := by
  ext i j
  simp only [IncoherentPurity.Adaptive.prelim,IncoherentPurity.Adaptive.shadow,
    IncoherentPurity.Adaptive.outer,linearEstimate,columnProjector,Matrix.vecMulVec,
    Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  push_cast
  field_simp
  <;> ring

end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23

theorem measuredColumn_continuous (d : ℕ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      fun i => z.1.val i z.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  exact continuous_pi (fun i => (continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val))





end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23



/-- HKOT23's required Haar reference high moments now follow from the
source concentration proof for the actual experiment, with no tail premise. -/
theorem haar_reference_even_trace_moment {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : 0 < m) (hN : d+1 ≤ N) (hp : p ≤ N)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) :
    0 ≤ (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂measuredBatchLaw m (haarReferenceLaw H) u) ∧
    (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂measuredBatchLaw m (haarReferenceLaw H) u) ≤
      2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p := by
  rw [haar_reference_even_trace_moment_eq hd H u hu m p hm]
  exact GKKT.uniform_even_trace_moment hd H u hu m N p hm hN hp hsamples

end HKOT23

end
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
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw HaarBasis)



theorem shadow_continuous (d : ℕ) : Continuous (shadow (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [shadow,outer,Matrix.sub_apply,Matrix.smul_apply]
  fun_prop

theorem prelim_error_continuous {d n : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : Fin n → (Fin d → ℂ) =>
      prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)) := by
  unfold prelim
  apply Continuous.sub _ continuous_const
  exact (continuous_finsetSum _ (fun i _ =>
    (shadow_continuous d).comp (continuous_apply i))).const_smul (1/(n:ℝ))



end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem measured_estimator_error_continuous {d m : ℕ} (hm : 0 < m)
    (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)) := by
  let C := fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
    fun t i => (x t).1.val i (x t).2
  have hC : Continuous C := continuous_pi (fun t =>
    (measuredColumn_continuous d).comp (continuous_apply t))
  have hc := ((GKKT.prelim_error_continuous (n := m) u).comp hC).neg
  have he : (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)) =
      (fun x => -(IncoherentPurity.Adaptive.prelim (C x)-
        Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
    funext x
    dsimp only [C]
    rw [prelim_selected_columns hm]
    abel
  rw [he]
  exact hc

theorem measured_estimator_trace_continuous {d m : ℕ} (hm : 0 < m)
    (u : EuclideanSpace ℂ (Fin d)) (k : ℕ) :
    Continuous (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^k)) := by
  have hc := (measured_estimator_error_continuous hm u).pow k
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hc))

end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) (lam : ℝ)
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) :
    (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂HKOT23.measuredBatchLaw m μ u) ≤
      2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p+
        ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*(Real.sqrt d*lam) := by
  have hm0 : 0 < m := by omega
  letI : IsProbabilityMeasure H.law := H.probability
  letI : IsProbabilityMeasure (HKOT23.haarReferenceLaw H) := HKOT23.transportBorelMeasure_probability H.law
  letI := HKOT23.measuredBatchLaw_probability m μ u hu
  letI := HKOT23.measuredBatchLaw_probability m (HKOT23.haarReferenceLaw H) u hu
  have horder : 2*p-1+1=2*p := by omega
  have hr := HKOT23.actual_trace_moment_replacement (k := 2*p-1) hd hm μ (HKOT23.haarReferenceLaw H)
    u hu lam (fun s hs => hTPE s (by omega))
  rw [horder] at hr
  have hiμ := (HKOT23.measured_estimator_trace_continuous hm0 u (2*p)).integrable_of_hasCompactSupport
    (μ := HKOT23.measuredBatchLaw m μ u) (HasCompactSupport.of_compactSpace _)
  have hiH := (HKOT23.measured_estimator_trace_continuous hm0 u (2*p)).integrable_of_hasCompactSupport
    (μ := HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u) (HasCompactSupport.of_compactSpace _)
  have hdiff := (Complex.re_le_norm _).trans hr
  simp only [Complex.sub_re] at hdiff
  simp only [← RCLike.re_eq_complex_re] at hdiff
  rw [← integral_re hiμ,← integral_re hiH] at hdiff
  simp only [RCLike.re_eq_complex_re] at hdiff
  have href := (HKOT23.haar_reference_even_trace_moment hd H u hu m N p hm0 hN hp hsamples).2
  linarith
