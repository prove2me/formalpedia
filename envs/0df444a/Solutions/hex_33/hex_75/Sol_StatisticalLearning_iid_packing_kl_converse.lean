-- Prove2me | solution 1 for StatisticalLearning.iid_packing_kl_converse
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T17:47:44.412616+00:00
-- url     : https://prove2.me/submissions/28d08c36-ff6a-4a2b-8c4f-91fae71147c2

import Mathlib

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal Function

private lemma tangent_klFun {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    Real.log u * r + 1 - u ≤ klFun r := by
  by_cases h0 : r = 0
  · simp [h0, klFun, hu.le]
  have h := mul_nonneg hu.le (klFun_nonneg (div_nonneg hr hu.le : 0 ≤ r / u))
  rw [klFun_apply, Real.log_div h0 hu.ne'] at h
  rw [klFun_apply]
  field_simp [hu.ne'] at h
  nlinarith

private lemma event_kl_lower {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) {M : ℝ} (hM : 1 ≤ M)
    (hq : M * ν.real s ≤ 1) :
    ENNReal.ofReal (Real.log M * μ.real s - Real.log 2) ≤ klDiv μ ν := by
  by_cases ht : klDiv μ ν = ⊤
  · simp [ht]
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp ht
  let r := fun x => (μ.rnDeriv ν x).toReal
  let a := (M - 1) / 2
  have hr : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hu : 0 < M := by linarith
  have hp : ∀ x, s.indicator (fun y => Real.log M * r y - a) x - Real.log 2 * r x + 1/2
                    ≤ klFun (r x) := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have h := tangent_klFun (r := r x) ENNReal.toReal_nonneg (u := M/2) (by positivity)
      rw [Real.log_div hu.ne' (by norm_num)] at h
      dsimp [a]
      linarith
    · rw [indicator_of_notMem hx]
      have h := tangent_klFun (r := r x) ENNReal.toReal_nonneg (u := 1/2) (by norm_num)
      rw [one_div, Real.log_inv] at h
      linarith
  have hi : Integrable (fun x => s.indicator (fun y => Real.log M * r y - a) x) ν := ((hr.const_mul (Real.log M)).sub (integrable_const a)).indicator hs
  have hx := integral_mono ((hi.sub (hr.const_mul (Real.log 2))).add (integrable_const (1/2)))
      ((integrable_klFun_rnDeriv_iff hac).2 hint) hp
  have hri : ∫ x in s, r x ∂ν = μ.real s := by
    simpa [r] using (setIntegral_toReal_rnDeriv_mul (f := fun _ => (1:ℝ)) hac hs)
  have hrall : ∫ x, r x ∂ν = 1 := by
    simpa [r] using Measure.integral_toReal_rnDeriv hac
  change (∫ x, s.indicator (fun y => Real.log M * r y - a) x - Real.log 2 * r x + 1/2 ∂ν) ≤
      ∫ x, klFun (r x) ∂ν at hx
  have his : Integrable (fun x => s.indicator (fun y => Real.log M * r y - a) x - Real.log 2 * r x) ν := hi.sub (hr.const_mul _)
  rw [integral_add his (integrable_const (1/2 : ℝ)),
      integral_sub hi (hr.const_mul (Real.log 2)), integral_indicator hs,
      integral_sub ((hr.const_mul _).integrableOn) (integrable_const _),
      integral_const_mul, integral_const_mul, hri, hrall] at hx
  simp [integral_const, measureReal_def, smul_eq_mul] at hx
  simp only [measureReal_def] at hq ⊢
  have hq0 := measureReal_nonneg (μ := ν) (s := s)
  apply (ENNReal.ofReal_le_ofReal ?_).trans (le_of_eq (ENNReal.ofReal_toReal ht))
  rw [toReal_klDiv_eq_integral_klFun hac]
  dsimp [a] at hx
  change _ ≤ ∫ x, klFun (r x) ∂ν
  nlinarith


/-- A randomized decoder which succeeds in pairwise disjoint regions for M alternatives costs
at least p log M − log 2 in KL divergence against any reference, for some alternative. -/
private theorem finite_packing_kl_converse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} (hM : 0 < M) (P : Fin M → Measure α) (Q : Measure α)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (K : Kernel α β) [IsMarkovKernel K] (B : Fin M → Set β)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Disjoint on B))
    (p : ℝ) (hs : ∀ i, ENNReal.ofReal p ≤ ((P i).bind K) (B i)) :
    ∃ i : Fin M, ENNReal.ofReal (p * Real.log M - Real.log 2) ≤ klDiv (P i) Q := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let Q' := K ∘ₘ Q
  have hprob : IsProbabilityMeasure Q' := inferInstanceAs (IsProbabilityMeasure (K ∘ₘ Q))
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have htotal : ∑ i, Q'.real (B i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd hB]
    exact measureReal_le_one
  obtain ⟨i, hi⟩ : ∃ i, (M : ℝ) * Q'.real (B i) ≤ 1 := by
    by_contra! hn
    have H := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun (i : Fin M) (_ : i ∈ Finset.univ) => hn i)
    simp [← Finset.mul_sum] at H
    nlinarith
  refine ⟨i, ?_⟩
  have hs' : p ≤ (K ∘ₘ P i).real (B i) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hs i)
  calc
    ENNReal.ofReal (p * Real.log M - Real.log 2) ≤
        ENNReal.ofReal (Real.log M * (K ∘ₘ P i).real (B i) - Real.log 2) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (Real.log_nonneg hm) (sub_nonneg.mpr hs')]
    _ ≤ klDiv (K ∘ₘ P i) Q' := event_kl_lower _ _ (hB i) hm hi
    _ ≤ klDiv (P i) Q := klDiv_comp_right_le (P i) Q K

/-- Relative entropy is unchanged by an invertible measurable change of variables. -/
private theorem klDiv_map_equiv' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  apply le_antisymm (klDiv_map_le P Q e.measurable)
  let _ := Measure.isProbabilityMeasure_map (μ := P) e.measurable.aemeasurable
  let _ := Measure.isProbabilityMeasure_map (μ := Q) e.measurable.aemeasurable
  simpa only [MeasurableEquiv.map_symm_map] using
    klDiv_map_le (P.map e) (Q.map e) e.symm.measurable

/-- The relative entropy of independent pairs is the sum of the marginal relative entropies. -/
private theorem klDiv_prod' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P Q : Measure A) (R S : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) = klDiv P Q + klDiv R S := by
  have hchain := klDiv_compProd_eq_add P Q (Kernel.const A R) (Kernel.const A S)
  simp only [Measure.compProd_const] at hchain
  rw [hchain]
  congr 1
  have hs := klDiv_map_equiv' (MeasurableEquiv.prodComm (α := A) (β := B)) (P.prod R) (P.prod S)
  change klDiv ((P.prod R).map Prod.swap) ((P.prod S).map Prod.swap) = _ at hs
  rw [Measure.prod_swap, Measure.prod_swap] at hs
  rw [← hs]
  simpa only [Measure.compProd_const] using klDiv_compProd_left R S (Kernel.const B P)

/-- Tensorization of KL for independent, identically distributed samples, including
the empty sample and singular pairs of laws. -/
private theorem klDiv_iid_pi {A : Type*} [MeasurableSpace A]
    (N : ℕ) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (Measure.pi fun _ : Fin N => P) (Measure.pi fun _ : Fin N => Q) =
      (N : ℝ≥0∞) * klDiv P Q := by
  induction N with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0, klDiv_self]
    simp
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => A) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => P) 0).map_eq
    have hq := (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => Q) 0).map_eq
    rw [← klDiv_map_equiv' e, hp, hq, klDiv_prod', ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Finite packing bound for a randomized decoder of independent samples and a common one-sample KL reference. -/
theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} (hM : 0 < M) (N : ℕ) (P : Fin M → Measure α) (Q : Measure α)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (K : Kernel (Fin N → α) β) [IsMarkovKernel K] (B : Fin M → Set β)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Disjoint on B))
    (p D : ℝ) (hD : ∀ i, klDiv (P i) Q ≤ ENNReal.ofReal D)
    (hs : ∀ i, ENNReal.ofReal p ≤ ((Measure.pi fun _ : Fin N => P i).bind K) (B i)) :
    ENNReal.ofReal (p * Real.log M - Real.log 2) ≤ (N : ℝ≥0∞) * ENNReal.ofReal D := by
  let μ (i : Fin M) : Measure (Fin N → α) := Measure.pi fun _ => P i
  let ν : Measure (Fin N → α) := Measure.pi fun _ => Q
  let (i : Fin M) : IsProbabilityMeasure (μ i) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => P i))
  let : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => Q))
  obtain ⟨i, hi⟩ := finite_packing_kl_converse hM μ ν K B hB hd p hs
  exact hi.trans ((klDiv_iid_pi N (P i) Q).le.trans (mul_le_mul_right (hD i) _))
