-- Prove2me | solution 1 for TraceEstimation.UnitVector.unit_vector_estimator_approximator
-- status  : ACCEPTED   (prove)
-- author  : @ryanshin
-- created : 2026-09-30T16:38:13.058058+00:00
-- url     : https://prove2.me/submissions/ff2fe808-1b88-4247-b5e0-3dc98be1b299

import Definitions.hex_b3.hex_b7.Def_TraceEstimation_UnitVector_unitVectorEstimator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.SubGaussian
import Definitions.hex_04.hex_2c.Def_TraceEstimation_UnitVector_rD
import Definitions.hex_8b.hex_5a.Def_TraceEstimation_Shared_IsApproximator

section

open MeasureTheory ProbabilityTheory Matrix Finset
namespace CTrace
open TraceEstimation.UnitVector

instance uniform_prob {n : ℕ} [NeZero n] : IsProbabilityMeasure (uniformIndex n) := by
  unfold uniformIndex
  infer_instance

instance sample_prob {n M : ℕ} [NeZero n] : IsProbabilityMeasure (indexSampleMeasure n M) := by
  unfold indexSampleMeasure
  infer_instance

theorem integral_uniform {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∫ i,f i ∂uniformIndex n)=(n : ℝ)⁻¹ * ∑ i,f i := by
  rw [integral_fintype ((MemLp.of_discrete (p:=1)).integrable le_rfl)]
  simp only [Measure.real,uniformIndex,uniformOn_univ,Measure.count_singleton,Fintype.card_fin,
    ENNReal.toReal_inv,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,one_div,smul_eq_mul,←Finset.mul_sum]

theorem integral_eval {n M : ℕ} [NeZero n] (f : Fin n → ℝ) (i : Fin M) :
    (∫ k,f (k i) ∂indexSampleMeasure n M)=(n : ℝ)⁻¹ * ∑ j,f j := by
  rw [←integral_uniform f]
  have hp:=measurePreserving_eval (fun _ : Fin M=>uniformIndex n) i
  rw [←hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable (by fun_prop)).symm

theorem estimator_diag {n M : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin M → Fin n) :
    unitVectorEstimator A M k=(n : ℝ)/(M : ℝ)*∑ i,A (k i) (k i) := by
  simp [unitVectorEstimator,Matrix.mulVec_single,single_dotProduct]

theorem unit_mean {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ k,unitVectorEstimator A 1 k ∂indexSampleMeasure n 1)=A.trace := by
  simp only [estimator_diag,Nat.cast_one,div_one,Fin.sum_univ_one]
  rw [integral_const_mul]
  rw [integral_eval (fun i=>A i i) (0 : Fin 1)]
  have hn : (n : ℝ)≠0:=by exact_mod_cast NeZero.ne n
  rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

theorem unit_variance {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    variance (unitVectorEstimator A 1) (indexSampleMeasure n 1)=
      (n : ℝ)*∑ i,A i i^2-A.trace^2 := by
  rw [variance_eq_sub (MemLp.of_discrete),unit_mean]
  congr 1
  change (∫ k,(unitVectorEstimator A 1 k)^2 ∂indexSampleMeasure n 1) = _
  simp only [estimator_diag,Nat.cast_one,div_one,Fin.sum_univ_one,mul_pow]
  rw [integral_const_mul]
  rw [integral_eval (fun i=>A i i^2) (0 : Fin 1)]
  have hn : (n : ℝ)≠0:=by exact_mod_cast NeZero.ne n
  field_simp

end CTrace
end

section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal
namespace CTrace
open TraceEstimation.UnitVector

theorem abs_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (c : ℝ≥0) (hX : HasSubgaussianMGF X c P) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2*Real.exp (-t^2/(2*c)) := by
  have he : {ω | t ≤ |X ω|}={ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,le_abs]
  rw [he]
  have h1:=hX.measure_ge_le ht
  have h2:=hX.neg.measure_ge_le ht
  have h3:=measureReal_union_le (μ:=P) {ω | t ≤ X ω} {ω | t ≤ -X ω}
  dsimp only [Pi.neg_apply] at h2
  linarith

theorem bounded_average_tail {n M : ℕ} [NeZero n] (hM : 0 < M) (f : Fin n → ℝ)
    (D : ℝ) (hD : 0 < D) (hf : ∀ i,f i∈Set.Icc 0 D) (t : ℝ) (ht : 0 ≤ t) :
    (indexSampleMeasure n M).real {k | t ≤ |(M : ℝ)⁻¹*∑ i,f (k i)-(n : ℝ)⁻¹*∑ j,f j|} ≤
      2*Real.exp (-2*(M : ℝ)*t^2/D^2) := by
  let m : ℝ:=(n : ℝ)⁻¹*∑ j,f j
  let Y : Fin M → (Fin M → Fin n) → ℝ:=fun i k=>f (k i)-m
  let c : ℝ≥0:=(‖D‖₊/2)^2
  have hsub : ∀ i,HasSubgaussianMGF (Y i) c (indexSampleMeasure n M) := by
    intro i
    have hh:=hasSubgaussianMGF_of_mem_Icc (μ:=indexSampleMeasure n M)
      (X:=fun k=>f (k i)) (Measurable.of_discrete.aemeasurable) (ae_of_all _ fun k=>hf (k i))
    rw [integral_eval] at hh
    simpa only [sub_zero] using hh
  have hind : iIndepFun Y (indexSampleMeasure n M) := by
    exact iIndepFun_pi (fun i=>(show Measurable (fun j=>f j-m) from by fun_prop).aemeasurable)
  have hs:=HasSubgaussianMGF.sum_of_iIndepFun (c:=fun _=>c) (s:=Finset.univ) hind (fun i _=>hsub i)
  have htail:=abs_tail (indexSampleMeasure n M) (fun k=>∑ i,Y i k) (∑ _ : Fin M,c)
    (by simpa using hs) ((M : ℝ)*t) (mul_nonneg (Nat.cast_nonneg _) ht)
  have hM0 : (M : ℝ)≠0:=by exact_mod_cast hM.ne'
  have he : {k : Fin M → Fin n | (M : ℝ)*t ≤ |∑ i,Y i k|}=
      {k | t ≤ |(M : ℝ)⁻¹*∑ i,f (k i)-m|} := by
    ext k
    have hx : (∑ i,Y i k)=(M : ℝ)*((M : ℝ)⁻¹*∑ i,f (k i)-m) := by
      simp [Y,Finset.sum_sub_distrib]
      field_simp
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,hx,abs_mul,abs_of_pos (by exact_mod_cast hM)]
    exact mul_le_mul_iff_right₀ (by exact_mod_cast hM)
  rw [he] at htail
  have hc : ((∑ _ : Fin M,c) : ℝ≥0)=(M : ℝ≥0)*c := by simp
  have hcval : (c : ℝ)=(D/2)^2 := by simp [c,Real.norm_eq_abs,abs_of_pos hD]
  convert htail using 1
  congr 2
  simp only [hc,NNReal.coe_mul,NNReal.coe_natCast,hcval]
  field_simp

end CTrace
end

section

open MeasureTheory ProbabilityTheory Matrix Finset
namespace CTrace
open TraceEstimation.UnitVector

theorem approximator_of_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hm : Measurable X) (a t δ : ℝ)
    (h : P.real {ω | t ≤ |X ω-a|} ≤ δ) : 1-δ ≤ P.real {ω | |X ω-a| ≤ t} := by
  have hb : P.real ({ω | |X ω-a| ≤ t}ᶜ) ≤ δ :=
    (measureReal_mono (by intro ω hω; simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_le] at hω ⊢; exact hω.le)).trans h
  have he:=measureReal_add_measureReal_compl (μ:=P) (s:={ω | |X ω-a| ≤ t}) (measurableSet_le (hm.sub_const a).abs measurable_const)
  rw [probReal_univ] at he
  linarith

theorem diag_max {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : A i i ≤ maxDiag A := by
  unfold maxDiag
  rw [dif_pos Finset.univ_nonempty]
  exact Finset.le_sup' (fun j=>A j j) (Finset.mem_univ i)

theorem diag_zero_of_trace_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hz : A.trace=0) : ∀ i,A i i=0 := by
  intro i
  have hh : A i i ≤ A.trace:=Finset.single_le_sum (f:=fun j=>A j j) (fun j _=>hA.diag_nonneg) (Finset.mem_univ i)
  exact le_antisymm (by simpa [hz] using hh) hA.diag_nonneg

theorem unit_approximator {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (_hδ1 : δ < 1) (M : ℕ) (hM : 0 < M)
    (hMbound : (1/2 : ℝ)*ε⁻¹^2*Real.log (2/δ)*rD A^2 ≤ (M : ℝ)) :
    TraceEstimation.Shared.IsApproximator (indexSampleMeasure n M) (unitVectorEstimator A M) A ε δ := by
  haveI : NeZero n:=⟨hn.ne'⟩
  by_cases hz : A.trace=0
  · have hd:=diag_zero_of_trace_zero A hA hz
    have he : unitVectorEstimator A M=0 := by
      funext k
      simp [estimator_diag,hd]
    simp [TraceEstimation.Shared.IsApproximator,he,hz,probReal_univ,hδ.le]
  have htr : 0 < A.trace:=lt_of_le_of_ne hA.trace_nonneg (Ne.symm hz)
  let D : ℝ:=(n : ℝ)*maxDiag A
  have hD : 0 < D := by
    have hh : A.trace ≤ D := by
      exact (Finset.sum_le_sum fun i _=>diag_max A i).trans_eq (by simp [D,Matrix.trace,Matrix.diag])
    exact htr.trans_le hh
  let f : Fin n → ℝ:=fun i=>(n : ℝ)*A i i
  have hf : ∀ i,f i∈Set.Icc 0 D := fun i=>⟨mul_nonneg (Nat.cast_nonneg _) hA.diag_nonneg,
    mul_le_mul_of_nonneg_left (diag_max A i) (Nat.cast_nonneg _)⟩
  have htail:=bounded_average_tail hM f D hD hf (ε*A.trace) (mul_pos hε htr).le
  have hn0 : (n : ℝ)≠0:=by exact_mod_cast hn.ne'
  have hmean : (n : ℝ)⁻¹*∑ i,f i=A.trace := by
    dsimp [f]
    rw [←Finset.mul_sum,←mul_assoc,inv_mul_cancel₀ hn0,one_mul]
    rfl
  have hest : ∀ k : Fin M → Fin n,(M : ℝ)⁻¹*∑ i,f (k i)=unitVectorEstimator A M k := by
    intro k
    rw [estimator_diag]
    simp only [f,←Finset.mul_sum,div_eq_mul_inv]
    ring
  simp only [hest,hmean] at htail
  have hlog : Real.log (2/δ) ≤ 2*(M : ℝ)*(ε*A.trace)^2/D^2 := by
    have hh:=mul_le_mul_of_nonneg_right hMbound (show 0 ≤ 2*(ε*A.trace)^2/D^2 by positivity)
    have he : ((1/2 : ℝ)*ε⁻¹^2*Real.log (2/δ)*rD A^2)*(2*(ε*A.trace)^2/D^2)=Real.log (2/δ) := by
      unfold rD
      dsimp [D]
      have hd0 : maxDiag A≠0 := by intro hh; simp [D,hh] at hD
      field_simp
      <;> ring
    rw [he] at hh
    calc
      _ ≤ (M : ℝ)*(2*(ε*A.trace)^2/D^2) := hh
      _ = _ := by ring
  have hexp : 2*Real.exp (-2*(M : ℝ)*(ε*A.trace)^2/D^2) ≤ δ := by
    calc
    _ ≤ 2*Real.exp (-Real.log (2/δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        _ = -(2*(M : ℝ)*(ε*A.trace)^2/D^2) := by ring
        _ ≤ _ := neg_le_neg hlog
    _ = δ := by
      rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) hδ)]
      field_simp
  exact approximator_of_tail (indexSampleMeasure n M) (unitVectorEstimator A M)
    Measurable.of_discrete A.trace (ε*A.trace) δ (htail.trans hexp)

end CTrace
end

section
open MeasureTheory ProbabilityTheory Matrix TraceEstimation TraceEstimation.UnitVector
theorem solution {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ) (hM : 0 < M)
    (hMbound : (1 / 2 : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) * rD A ^ 2 ≤ (M : ℝ)) :
    Shared.IsApproximator (indexSampleMeasure n M) (unitVectorEstimator A M) A ε δ := by
  exact CTrace.unit_approximator hn A hA ε δ hε hδ hδ1 M hM hMbound

end
