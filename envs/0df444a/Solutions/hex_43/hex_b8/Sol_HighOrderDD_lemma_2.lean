-- Prove2me | solution 1 for HighOrderDD.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T18:30:43.647489+00:00
-- url     : https://prove2.me/submissions/d71af67f-1690-46de-8e8d-9ca978844c40

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching

set_option autoImplicit false
open scoped BigOperators Interval
open MeasureTheory

namespace HighOrderDD

lemma tau_le_iff_segIndex {r : ℕ} {τ : Fin r → ℝ} (hτ : StrictMono τ)
    (t : ℝ) (j : Fin r) :
    τ j ≤ t ↔ j.castSucc < segIndex τ t := by
  classical
  let A := Finset.univ.filter (fun i : Fin r => τ i ≤ t)
  have hcard : A.card = (segIndex τ t).val := rfl
  constructor
  · intro hj
    by_contra hnot
    have hsub : Finset.Iic j ⊆ A := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hτ.monotone hi).trans hj
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    change j.val + 1 ≤ A.card at hc
    have hle : (segIndex τ t).val ≤ j.val := by
      exact Nat.le_of_not_gt (fun h => hnot h)
    omega
  · intro hjk
    by_contra hj
    have htj : t < τ j := lt_of_not_ge hj
    have hsub : A ⊆ Finset.Iio j := by
      intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      exact hτ.lt_iff_lt.mp (hi.trans_lt htj)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    change A.card ≤ j.val at hc
    have hlt : j.val < (segIndex τ t).val := hjk
    omega


/-- The pulse indices at which the segment signs change. -/
noncomputable def changes {r : ℕ} (s : Fin (r + 1) → ℝ) : Finset (Fin r) :=
  Finset.univ.filter (fun j => s j.castSucc ≠ s j.succ)

/-- The sign changes before segment `k`. -/
noncomputable def before {r : ℕ} (s : Fin (r + 1) → ℝ) (k : Fin (r + 1)) : Finset (Fin r) :=
  (changes s).filter (fun j => j.castSucc < k)

lemma before_zero {r : ℕ} (s : Fin (r + 1) → ℝ) : before s 0 = ∅ := by
  ext j
  simp [before]

lemma before_succ {r : ℕ} (s : Fin (r + 1) → ℝ) (i : Fin r) :
    before s i.succ = if s i.castSucc ≠ s i.succ then insert i (before s i.castSucc)
      else before s i.castSucc := by
  classical
  by_cases hi : s i.castSucc ≠ s i.succ
  · rw [if_pos hi]
    ext j
    simp only [before, changes, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp only [hji, false_or]
      constructor
      · rintro ⟨hj, hle⟩
        exact ⟨hj, lt_of_le_of_ne hle hji⟩
      · rintro ⟨hj, hlt⟩
        exact ⟨hj, hlt.le⟩
  · rw [if_neg hi]
    ext j
    simp only [before, changes, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    constructor
    · rintro ⟨hj, hle⟩
      by_cases hji : j = i
      · subst j
        exact False.elim (hi hj)
      · exact ⟨hj, lt_of_le_of_ne hle hji⟩
    · rintro ⟨hj, hlt⟩
      exact ⟨hj, hlt.le⟩

lemma s_eq_zero_mul_neg_one_pow {r : ℕ} (s : Fin (r + 1) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (k : Fin (r + 1)) :
    s k = s 0 * (-1 : ℝ) ^ (before s k).card := by
  induction k using Fin.induction with
  | zero => simp [before_zero]
  | succ i ih =>
      by_cases hi : s i.castSucc ≠ s i.succ
      · have hflip : s i.succ = -s i.castSucc := by
          rcases hs i.castSucc with h | h <;> rcases hs i.succ with h' | h' <;>
            simp [h, h'] at hi ⊢
        have hnot : i ∉ before s i.castSucc := by simp [before]
        rw [hflip, ih, before_succ, if_pos hi, Finset.card_insert_of_notMem hnot,
          pow_succ]
        ring
      · have hsame : s i.succ = s i.castSucc := (not_ne_iff.mp hi).symm
        rw [hsame, ih, before_succ, if_neg hi]


/-- The sign changes at and after segment `k`. -/
noncomputable def after {r : ℕ} (s : Fin (r + 1) → ℝ) (k : Fin (r + 1)) : Finset (Fin r) :=
  (changes s).filter (fun j => k ≤ j.castSucc)

/-- Product of one linear factor for each actual sign change. -/
noncomputable def changePoly {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ) : Polynomial ℝ :=
  ∏ j ∈ changes s, (Polynomial.X - Polynomial.C (τ j))

lemma eval_changePoly {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ) (t : ℝ) :
    (changePoly τ s).eval t = ∏ j ∈ changes s, (t - τ j) := by
  simp [changePoly, Polynomial.eval_prod]

lemma natDegree_changePoly {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ) :
    (changePoly τ s).natDegree = (changes s).card := by
  classical
  rw [changePoly, Polynomial.natDegree_prod]
  · simp
  · intro i hi
    exact Polynomial.X_sub_C_ne_zero (τ i)

lemma eval_changePoly_eq_pow_mul_abs {r : ℕ} {τ : Fin r → ℝ} (hτ : StrictMono τ)
    (s : Fin (r + 1) → ℝ) (t : ℝ) (ht : ∀ j, t ≠ τ j) :
    (changePoly τ s).eval t = (-1 : ℝ) ^ (after s (segIndex τ t)).card *
      |(changePoly τ s).eval t| := by
  classical
  have hfactor (j : Fin r) :
      t - τ j = (if segIndex τ t ≤ j.castSucc then (-1 : ℝ) else 1) * |t - τ j| := by
    by_cases hj : segIndex τ t ≤ j.castSucc
    · rw [if_pos hj]
      have hle : ¬τ j ≤ t := by
        rw [tau_le_iff_segIndex hτ]
        exact not_lt_of_ge hj
      have hlt : t < τ j := lt_of_not_ge hle
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    · rw [if_neg hj]
      have hle : τ j ≤ t := (tau_le_iff_segIndex hτ t j).mpr (lt_of_not_ge hj)
      have hlt : τ j < t := lt_of_le_of_ne hle (Ne.symm (ht j))
      rw [abs_of_pos (sub_pos.mpr hlt)]
      ring
  rw [eval_changePoly, Finset.abs_prod]
  calc
    (∏ j ∈ changes s, (t - τ j)) =
        ∏ j ∈ changes s, ((if segIndex τ t ≤ j.castSucc then (-1 : ℝ) else 1) *
          |t - τ j|) := Finset.prod_congr rfl (fun j _ => hfactor j)
    _ = (∏ j ∈ changes s, if segIndex τ t ≤ j.castSucc then (-1 : ℝ) else 1) *
          ∏ j ∈ changes s, |t - τ j| := Finset.prod_mul_distrib
    _ = (∏ j ∈ after s (segIndex τ t), (-1 : ℝ)) * ∏ j ∈ changes s, |t - τ j| := by
      rw [after, Finset.prod_filter]
    _ = (-1 : ℝ) ^ (after s (segIndex τ t)).card * ∏ j ∈ changes s, |t - τ j| := by
      rw [Finset.prod_const]

lemma before_card_add_after_card {r : ℕ} (s : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (before s k).card + (after s k).card = (changes s).card := by
  classical
  have ha : after s k = (changes s).filter (fun j => ¬j.castSucc < k) := by
    ext j
    simp [after, not_lt]
  rw [ha]
  exact Finset.card_filter_add_card_filter_not (s := changes s) (fun j => j.castSucc < k)

lemma s_mul_eval_changePoly {r : ℕ} {τ : Fin r → ℝ} (hτ : StrictMono τ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (t : ℝ) (ht : ∀ j, t ≠ τ j) :
    s (segIndex τ t) * (changePoly τ s).eval t =
      (s 0 * (-1 : ℝ) ^ (changes s).card) * |(changePoly τ s).eval t| := by
  calc
    s (segIndex τ t) * (changePoly τ s).eval t =
        (s 0 * (-1 : ℝ) ^ (before s (segIndex τ t)).card) * (changePoly τ s).eval t := by
      rw [s_eq_zero_mul_neg_one_pow s hs]
    _ = (s 0 * (-1 : ℝ) ^ (before s (segIndex τ t)).card) *
        ((-1 : ℝ) ^ (after s (segIndex τ t)).card * |(changePoly τ s).eval t|) :=
      congrArg (fun z : ℝ => (s 0 * (-1 : ℝ) ^ (before s (segIndex τ t)).card) * z)
        (eval_changePoly_eq_pow_mul_abs hτ s t ht)
    _ = (s 0 * ((-1 : ℝ) ^ (before s (segIndex τ t)).card *
        (-1 : ℝ) ^ (after s (segIndex τ t)).card)) * |(changePoly τ s).eval t| := by ring
    _ = (s 0 * (-1 : ℝ) ^ (changes s).card) * |(changePoly τ s).eval t| := by
      rw [← pow_add, before_card_add_after_card]

end HighOrderDD

open MeasureTheory Set Filter Polynomial
open scoped Interval BigOperators

set_option autoImplicit false

namespace HighOrderDD

/-- The segment index is nondecreasing in time. -/
lemma monotone_segIndex {r : ℕ} (τ : Fin r → ℝ) : Monotone (segIndex τ) := by
  intro a b hab
  change (Finset.univ.filter (fun i => τ i ≤ a)).card ≤
    (Finset.univ.filter (fun i => τ i ≤ b)).card
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hab

/-- Any labelling of the switching segments gives a measurable step function. -/
lemma measurable_switchStep {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ) :
    Measurable (fun t => s (segIndex τ t)) :=
  (measurable_of_finite s).comp (monotone_segIndex τ).measurable

lemma finite_pulseSet {r : ℕ} (τ : Fin r → ℝ) : {t : ℝ | ∃ i, t = τ i}.Finite := by
  have h : {t : ℝ | ∃ i, t = τ i} = Set.range τ := by
    ext t
    simp [eq_comm]
  rw [h]
  exact Set.finite_range τ

/-- A switching function is determined by its labelled step function away from the null
set of pulse times. -/
lemma ae_switchStep {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (segIndex τ t)) :
    ∀ᵐ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → y t = s (segIndex τ t) := by
  rw [MeasureTheory.ae_iff]
  apply measure_mono_null (t := {t : ℝ | ∃ i, t = τ i})
  · intro t ht
    simp only [Set.mem_setOf_eq, Classical.not_imp] at ht
    by_contra hp
    exact ht.2 (hy t ht.1 (fun i hti => hp ⟨i, hti⟩))
  · exact (finite_pulseSet τ).measure_zero volume

lemma integrableOn_Icc_switchStep {r : ℕ} (τ : Fin r → ℝ) (s : Fin (r + 1) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    IntegrableOn (fun t => s (segIndex τ t)) (Set.Icc (0 : ℝ) 1) := by
  apply IntegrableOn.of_bound (by simp)
    (measurable_switchStep τ s).aestronglyMeasurable.restrict 1
  filter_upwards [] with t
  rcases hs (segIndex τ t) with h | h <;> simp [h]

lemma integrableOn_Icc_of_switching {r : ℕ} (τ : Fin r → ℝ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (segIndex τ t)) :
    IntegrableOn y (Set.Icc (0 : ℝ) 1) := by
  apply (integrableOn_Icc_switchStep τ s hs).congr_fun_ae
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [ae_switchStep τ s y hy] with t ht hti
  exact (ht hti).symm

lemma intervalIntegrable_of_switching {r : ℕ} (τ : Fin r → ℝ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (segIndex τ t)) :
    IntervalIntegrable y volume 0 1 := by
  apply IntegrableOn.intervalIntegrable
  simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
    integrableOn_Icc_of_switching τ s hs y hy

lemma intervalIntegrable_momentIntegrand_of_switching {r : ℕ} (τ : Fin r → ℝ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (segIndex τ t)) (m : ℕ) :
    IntervalIntegrable (fun t => y t * t ^ m) volume 0 1 :=
  (intervalIntegrable_of_switching τ s hs y hy).mul_continuousOn
    ((continuous_id.pow m).continuousOn)

/-- Strict positivity after discarding arbitrary values on a null set. -/
lemma integral_pos_of_ae_eq_abs {f p : ℝ → ℝ} (hp : Continuous p)
    (hpne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, p x ≠ 0)
    (h : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → f t = |p t|) :
    0 < ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_congr_ae h]
  apply intervalIntegral.integral_pos (by norm_num) hp.abs.continuousOn
  · intro x hx
    exact abs_nonneg _
  · obtain ⟨x, hx, hpx⟩ := hpne
    exact ⟨x, Set.Ioo_subset_Icc_self hx, abs_pos.mpr hpx⟩

/-- Nonvanishing after discarding arbitrary values on a null set, for either fixed sign. -/
lemma integral_ne_zero_of_ae_eq_sign_abs {f p : ℝ → ℝ} (hp : Continuous p)
    (hpne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, p x ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → f t = ε * |p t|) :
    (∫ t in (0 : ℝ)..1, f t) ≠ 0 := by
  rcases hε with rfl | rfl
  · have hp' := integral_pos_of_ae_eq_abs hp hpne (by simpa using h)
    exact ne_of_gt hp'
  · have hneg : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 →
        (fun x => -f x) t = |p t| := by
      filter_upwards [h] with t ht hu
      rw [ht hu]
      ring
    have hp' := integral_pos_of_ae_eq_abs hp hpne hneg
    rw [intervalIntegral.integral_neg] at hp'
    exact ne_of_lt (neg_pos.mp hp')

/-- Integrating against a polynomial evaluates the finite coefficient sum of moments. -/
lemma integral_mul_eval_eq_sum (y : ℝ → ℝ) (p : Polynomial ℝ)
    (hint : ∀ m ≤ p.natDegree, IntervalIntegrable (fun t => y t * t ^ m) volume 0 1) :
    (∫ t in (0 : ℝ)..1, y t * Polynomial.eval t p) =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * moment y m := by
  have heval (t : ℝ) : y t * Polynomial.eval t p =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * (y t * t ^ m) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  simp_rw [heval]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul, moment]
  · intro m hm
    exact (hint m (Nat.le_of_lt_succ (Finset.mem_range.1 hm))).const_mul _

lemma integral_mul_eval_eq_zero (y : ℝ → ℝ) (p : Polynomial ℝ)
    (hint : ∀ m ≤ p.natDegree, IntervalIntegrable (fun t => y t * t ^ m) volume 0 1)
    (hzero : ∀ m ≤ p.natDegree, moment y m = 0) :
    (∫ t in (0 : ℝ)..1, y t * Polynomial.eval t p) = 0 := by
  rw [integral_mul_eval_eq_sum y p hint]
  apply Finset.sum_eq_zero
  intro m hm
  rw [hzero m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)), mul_zero]

lemma exists_eval_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Polynomial.eval x p ≠ 0 := by
  by_contra h
  push_neg at h
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ p.rootSet ℝ := by
    intro x hx
    exact (Polynomial.mem_rootSet_of_ne hp).2 (by simpa using h x hx)
  have hfin : (Set.Ioo (0 : ℝ) 1).Finite := (p.rootSet_finite ℝ).subset hsub
  exact (Set.Ioo_infinite (by norm_num)) hfin

/-- The complete analytic step of Lemma 2, isolated from the construction of the sign
polynomial. -/
lemma degree_ge_of_ae_mul_eval_eq_sign_abs {K : ℕ} (y : ℝ → ℝ)
    (p : Polynomial ℝ) (hp : p ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ m ≤ p.natDegree, IntervalIntegrable (fun t => y t * t ^ m) volume 0 1)
    (hmom : ∀ m < K, moment y m = 0)
    (h : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 →
      y t * Polynomial.eval t p = ε * |Polynomial.eval t p|) :
    K ≤ p.natDegree := by
  by_contra hnot
  have hd : p.natDegree < K := Nat.lt_of_not_ge hnot
  have hz := integral_mul_eval_eq_zero y p hint
    (fun m hm => hmom m (hm.trans_lt hd))
  exact (integral_ne_zero_of_ae_eq_sign_abs p.continuous (exists_eval_ne_zero hp)
    ε hε h) hz

end HighOrderDD

open scoped BigOperators Interval
open MeasureTheory Set Filter Polynomial
open HighOrderDD

theorem solution (K r : ℕ) (τ : Fin r → ℝ) (hτ : HighOrderDD.IsPulseTimes τ)
    (s : Fin (r + 1) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (HighOrderDD.segIndex τ t))
    (hmom : ∀ m < K, HighOrderDD.moment y m = 0) : K ≤ r := by
  classical
  by_contra hKr
  have hrK : r < K := Nat.lt_of_not_ge hKr
  let p := HighOrderDD.changePoly τ s
  let ε : ℝ := s 0 * (-1 : ℝ) ^ (HighOrderDD.changes s).card
  have hp0 : p ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hs 0 with h0 | h0 <;>
      rcases neg_one_pow_eq_or (R := ℝ) (HighOrderDD.changes s).card with hp | hp <;>
      simp [ε, h0, hp]
  have hcard : p.natDegree ≤ r := by
    rw [show p.natDegree = (HighOrderDD.changes s).card from
      HighOrderDD.natDegree_changePoly τ s]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
  have hint : ∀ m ≤ p.natDegree,
      IntervalIntegrable (fun t => y t * t ^ m) volume 0 1 := by
    intro m hm
    exact HighOrderDD.intervalIntegrable_momentIntegrand_of_switching τ s hs y hy m
  have hzero : ∀ m ≤ p.natDegree, HighOrderDD.moment y m = 0 := by
    intro m hm
    exact hmom m (lt_of_le_of_lt (hm.trans hcard) hrK)
  have hIp0 : (∫ t in (0 : ℝ)..1, y t * Polynomial.eval t p) = 0 :=
    HighOrderDD.integral_mul_eval_eq_zero y p hint hzero
  have hpulse : ∀ᵐ t : ℝ, ∀ i, t ≠ τ i := by
    rw [ae_all_iff]
    intro i
    simp [MeasureTheory.ae_iff]
  have hsign : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 →
      y t * Polynomial.eval t p = ε * |Polynomial.eval t p| := by
    filter_upwards [HighOrderDD.ae_switchStep τ s y hy, hpulse] with t ht hne hmem
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
    rw [ht (Set.Ioc_subset_Icc_self hmem)]
    exact HighOrderDD.s_mul_eval_changePoly hτ.1 s hs t hne
  have hIpne : (∫ t in (0 : ℝ)..1, y t * Polynomial.eval t p) ≠ 0 :=
    HighOrderDD.integral_ne_zero_of_ae_eq_sign_abs p.continuous
      (HighOrderDD.exists_eval_ne_zero hp0) ε hε hsign
  exact hIpne hIp0

#print axioms solution
