-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.spm_revenue_formula
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:24.471824+00:00
-- url     : https://prove2.me/submissions/ed753480-47e7-45fc-bbf0-e7419a8f648d

import Mathlib
import Definitions.hex_82.hex_b3.Def_SeqPostedPricing_MatroidSPM_spmOffered
import Definitions.hex_72.hex_02.Def_SeqPostedPricing_MatroidSPM_spmRevenue
open MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.all false
open MeasureTheory Set SeqPostedPricing.MatroidSPM
namespace Round5ScoutFormula
lemma update_measurable {n : ℕ} (i : Fin n) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

lemma update_mp {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨update_measurable i, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (update_measurable i) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' (univ.pi s)
      = (univ.pi (Function.update s i univ)) ×ˢ (s i) := by
    ext ⟨v, w⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; have := h j; rwa [Function.update_of_ne hj] at this
      · have := h i; rwa [Function.update_self] at this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; have := h1 j; rwa [Function.update_of_ne hj] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), Function.update_self, measure_univ,
    one_mul, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => μ j (s j)), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ≠ i := by simpa using hj
  rw [Function.update_of_ne this]

lemma spm_zero {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) : spmServedBefore Feas p active σ v 0 = ∅ := by
  simp [spmServedBefore]

lemma spm_succ {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    spmServedBefore Feas p active σ v (m + 1)
      = spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm⟩) := by
  unfold spmServedBefore
  rw [List.take_add_one, List.foldl_append]
  simp [hm]

lemma step_cases {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (v : Fin n → ℝ) (A : Finset (Fin n)) (x : Fin n) :
    (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x ∧ spmStep Feas p active v A x = insert x A) ∨
    (¬ (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x) ∧ spmStep Feas p active v A x = A) := by
  unfold spmStep
  by_cases h : x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x
  · left; exact ⟨h.1, h.2.1, h.2.2, if_pos h⟩
  · right; exact ⟨h, if_neg h⟩


lemma spm_congr {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v v' : Fin n → ℝ) (h : ∀ j, p j ≤ v j ↔ p j ≤ v' j) (m : ℕ) :
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  have e : spmStep Feas p active v = spmStep Feas p active v' := by
    funext A i
    unfold spmStep
    have hi := h i
    by_cases h1 : i ∈ active ∧ Feas (insert i A) ∧ p i ≤ v i
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hi.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hi.2 h2.2.2⟩)]
  simp only [spmServedBefore, e]

lemma spm_meas {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (m : ℕ) (j : Fin n) :
    MeasurableSet {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v m}
      = b ⁻¹' {β | j ∈ spmServedBefore Feas p active σ (w β) m} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

section Mat
variable {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
  (σ : Fin n ≃ Fin n)

lemma spm_mem (v : Fin n → ℝ) (j : Fin n) : ∀ m : ℕ, m ≤ n →
    (j ∈ spmServedBefore Feas p active σ v m ↔
      ((σ.symm j).val < m ∧ j ∈ active ∧
        Feas (insert j (spmServedBefore Feas p active σ v (σ.symm j).val)) ∧ p j ≤ v j)) := by
  intro m
  induction m with
  | zero => intro _; simp [spm_zero]
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    have ih := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    by_cases hjx : j = σ ⟨m, hm'⟩
    · have hidx : (σ.symm j).val = m := by rw [hjx]; simp
      have hjS : j ∉ spmServedBefore Feas p active σ v m := by
        intro h; have := (ih.1 h).1; omega
      rw [hidx]
      rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
        with ⟨ha, hf, hpv, he⟩ | ⟨hno, he⟩
      · rw [he]
        constructor
        · intro _
          rw [hjx]
          exact ⟨by omega, ha, hf, hpv⟩
        · intro _
          rw [hjx]; exact Finset.mem_insert_self _ _
      · rw [he]
        constructor
        · intro h; exact absurd h hjS
        · rintro ⟨_, ha, hf, hpv⟩
          rw [hjx] at ha hf hpv
          exact absurd ⟨ha, hf, hpv⟩ hno
    · have hidx : (σ.symm j).val ≠ m := by
        intro h
        apply hjx
        have : σ.symm j = ⟨m, hm'⟩ := Fin.ext h
        rw [← this, Equiv.apply_symm_apply]
      have hmem : j ∈ spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          ↔ j ∈ spmServedBefore Feas p active σ v m := by
        rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          with ⟨_, _, _, he⟩ | ⟨_, he⟩
        · rw [he, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · exact absurd h hjx
            · exact h
          · exact fun h => Or.inr h
        · rw [he]
      rw [hmem, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma spm_congr_lt (v v' : Fin n → ℝ) : ∀ m : ℕ, m ≤ n →
    (∀ k : Fin n, k.val < m → (p (σ k) ≤ v (σ k) ↔ p (σ k) ≤ v' (σ k))) →
    spmServedBefore Feas p active σ v m = spmServedBefore Feas p active σ v' m := by
  intro m
  induction m with
  | zero => intro _ _; rw [spm_zero, spm_zero]
  | succ m ih =>
    intro hm h
    have hm' : m < n := hm
    rw [spm_succ _ _ _ _ _ m hm', spm_succ _ _ _ _ _ m hm', ih hm'.le (fun k hk => h k (by omega))]
    have hx := h ⟨m, hm'⟩ (by simp)
    unfold spmStep
    by_cases h1 : σ ⟨m, hm'⟩ ∈ active ∧
        Feas (insert (σ ⟨m, hm'⟩) (spmServedBefore Feas p active σ v' m)) ∧
        p (σ ⟨m, hm'⟩) ≤ v (σ ⟨m, hm'⟩)
    · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, hx.1 h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, hx.2 h2.2.2⟩)]

lemma spm_update (v : Fin n → ℝ) (j : Fin n) (w : ℝ) :
    spmServedBefore Feas p active σ (Function.update v j w) (σ.symm j).val
      = spmServedBefore Feas p active σ v (σ.symm j).val := by
  refine spm_congr_lt Feas p active σ _ _ _ (σ.symm j).isLt.le (fun k hk => ?_)
  have hne : σ k ≠ j := by
    intro h; rw [← h, Equiv.symm_apply_apply] at hk; exact lt_irrefl _ hk
  rw [Function.update_of_ne hne]

lemma spm_meas_gen (P : Finset (Fin n) → Prop) (m : ℕ) :
    MeasurableSet {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)} := by
  classical
  let b : (Fin n → ℝ) → (Fin n → Bool) := fun v i => decide (p i ≤ v i)
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun β i => if β i then p i else p i - 1
  have hb : Measurable b := by
    refine measurable_pi_lambda _ fun i => ?_
    refine measurable_to_countable' fun x => ?_
    cases x
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {false} = {v | v i < p i} := by
        ext v; simp
      rw [e]; exact measurableSet_lt (measurable_pi_apply i) measurable_const
    · have e : (fun v : Fin n → ℝ => decide (p i ≤ v i)) ⁻¹' {true} = {v | p i ≤ v i} := by
        ext v; simp
      rw [e]; exact measurableSet_le measurable_const (measurable_pi_apply i)
  have hwb : ∀ v, ∀ i, p i ≤ v i ↔ p i ≤ w (b v) i := by
    intro v i
    by_cases h : p i ≤ v i <;> simp [w, b, h] <;> linarith
  have e : {v : Fin n → ℝ | P (spmServedBefore Feas p active σ v m)}
      = b ⁻¹' {β | P (spmServedBefore Feas p active σ (w β) m)} := by
    ext v
    simp only [mem_setOf_eq, mem_preimage]
    rw [spm_congr Feas p active σ v (w (b v)) (hwb v)]
  rw [e]
  exact hb (MeasurableSet.of_discrete)

end Mat

lemma prob_split {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n)
    (E : Set (Fin n → ℝ)) (hEm : MeasurableSet E)
    (hE : ∀ v w, Function.update v j w ∈ E ↔ v ∈ E) (c : ℝ) :
    Measure.pi μ ({v | c ≤ v j} ∩ E) = Measure.pi μ E * μ j (Ici c) := by
  have hmp := update_mp μ j
  have hX : MeasurableSet ({v : Fin n → ℝ | c ≤ v j} ∩ E) :=
    (measurableSet_le measurable_const (measurable_pi_apply j)).inter hEm
  rw [← hmp.measure_preimage hX.nullMeasurableSet]
  have e : (fun z : (Fin n → ℝ) × ℝ => Function.update z.1 j z.2) ⁻¹' ({v | c ≤ v j} ∩ E)
      = E ×ˢ Ici c := by
    ext ⟨v, w⟩
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, Function.update_self, mem_prod,
      mem_Ici, hE]
    exact and_comm
  rw [e, Measure.prod_prod]


end Round5ScoutFormula
open Round5ScoutFormula
theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : Fin n → ℝ) (active : Finset (Fin n)) (σ : Fin n ≃ Fin n) :
    spmRevenue Feas μ p active σ =
      ∑ t : Fin n, (Measure.pi μ {v | spmOffered Feas p active σ v t}).toReal
        * (μ (σ t) (Set.Ici (p (σ t)))).toReal * p (σ t) := by
  classical
  have hmeas (j : Fin n) :
      MeasurableSet {v : Fin n → ℝ | spmOffered Feas p active σ v (σ.symm j)} := by
    simpa only [spmOffered, Equiv.apply_symm_apply] using
      spm_meas_gen Feas p active σ (fun A => j ∈ active ∧ Feas (insert j A)) (σ.symm j).val
  have hpr (j : Fin n) :
      Measure.pi μ {v | j ∈ spmServedBefore Feas p active σ v n} =
        Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm j)} * μ j (Set.Ici (p j)) := by
    have he : {v : Fin n → ℝ | j ∈ spmServedBefore Feas p active σ v n} =
        {v | p j ≤ v j} ∩ {v | spmOffered Feas p active σ v (σ.symm j)} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, spmOffered, Equiv.apply_symm_apply]
      rw [spm_mem Feas p active σ v j n le_rfl]
      have := (σ.symm j).isLt
      tauto
    rw [he]
    apply prob_split μ j _ (hmeas j)
    intro v w
    simp only [Set.mem_setOf_eq, spmOffered, Equiv.apply_symm_apply]
    rw [spm_update]
  have he : (fun v => ∑ i ∈ spmServedBefore Feas p active σ v n, p i) =
      fun v => ∑ i : Fin n,
        {v | i ∈ spmServedBefore Feas p active σ v n}.indicator (fun _ => p i) v := by
    funext v
    simp only [Set.indicator, Set.mem_setOf_eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  unfold spmRevenue
  rw [he, integral_finset_sum _ (fun i _ => (integrable_const (p i)).indicator
    (spm_meas Feas p active σ n i))]
  have ht : ∀ i : Fin n,
      (∫ v, {v | i ∈ spmServedBefore Feas p active σ v n}.indicator
        (fun _ => p i) v ∂(Measure.pi μ)) =
        (Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm i)}).toReal *
          (μ i (Set.Ici (p i))).toReal * p i := by
    intro i
    rw [integral_indicator_const _ (spm_meas Feas p active σ n i), measureReal_def,
      smul_eq_mul, hpr i, ENNReal.toReal_mul]
  simp_rw [ht]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp σ (fun i => (Measure.pi μ {v | spmOffered Feas p active σ v (σ.symm i)}).toReal *
      (μ i (Set.Ici (p i))).toReal * p i)).symm
