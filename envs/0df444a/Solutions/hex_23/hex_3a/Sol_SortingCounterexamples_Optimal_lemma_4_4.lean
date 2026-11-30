-- Prove2me | solution 1 for SortingCounterexamples.Optimal.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:53.452081+00:00
-- url     : https://prove2.me/submissions/820a9d7f-30ff-495e-852e-aa8cbde0ba53

import Mathlib
import Definitions.hex_7d.hex_9c.Def_SortingCounterexamples_Optimal_WeightedUpdate

open MeasureTheory
open scoped ENNReal

namespace F4

def T (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < t) ∧ ∀ a b : Fin n, a < b → x a < x b}

lemma mp_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a < g a) := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

lemma measurableSet_T (n : ℕ) (t : ℝ) : MeasurableSet (T n t) := by
  apply measurableSet_setOfPred.2
  refine Measurable.and (Measurable.forall fun i => (mp_lt measurable_const (measurable_pi_apply i)).and
    (mp_lt (measurable_pi_apply i) measurable_const)) ?_
  exact Measurable.forall fun a => Measurable.forall fun b => measurable_const.imp
    (mp_lt (measurable_pi_apply a) (measurable_pi_apply b))

def S (n : ℕ) (t : ℝ) : Set (ℝ × (Fin n → ℝ)) := {p | 0 < p.1 ∧ p.1 < t ∧ p.2 ∈ T n p.1}

lemma measurableSet_S (n : ℕ) (t : ℝ) : MeasurableSet (S n t) := by
  apply measurableSet_setOfPred.2
  refine (mp_lt measurable_const measurable_fst).and ((mp_lt measurable_fst measurable_const).and ?_)
  refine Measurable.and (Measurable.forall fun i =>
    (mp_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).and
    (mp_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)) ?_
  exact Measurable.forall fun a => Measurable.forall fun b => measurable_const.imp
    (mp_lt ((measurable_pi_apply a).comp measurable_snd) ((measurable_pi_apply b).comp measurable_snd))

lemma T_succ_eq (n : ℕ) (t : ℝ) :
    T (n + 1) t = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)) ⁻¹' S n t := by
  ext x
  simp only [T, S, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, Fin.succAbove_last, Fin.removeNth]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h1 _).1, (h1 _).2, fun i => ⟨(h1 _).1, h2 _ _ (Fin.castSucc_lt_last i)⟩,
      fun a b hab => h2 _ _ (Fin.castSucc_lt_castSucc_iff.2 hab)⟩
  · rintro ⟨h0, ht, h1, h2⟩
    have key : ∀ i : Fin (n+1), i ≠ Fin.last n → x i < x (Fin.last n) := by
      intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact (h1 j).2
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · by_cases hi : i = Fin.last n
      · subst hi; exact ⟨h0, ht⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        exact ⟨(h1 j).1, (h1 j).2.trans ht⟩
    · have ha : a ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hab (Fin.le_last b))
      by_cases hb : b = Fin.last n
      · subst hb; exact key a ha
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 ha
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hb
        exact h2 j k (Fin.castSucc_lt_castSucc_iff.1 hab)

lemma T_nonpos {n : ℕ} (t : ℝ) (ht : t ≤ 0) (hn : 0 < n) : T n t = ∅ := by
  ext x
  simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  have := h ⟨0, hn⟩
  linarith [this.1, this.2]

theorem volume_T (n : ℕ) : ∀ t : ℝ, 0 ≤ t →
    volume (T n t) = ENNReal.ofReal (t ^ n / (Nat.factorial n)) := by
  induction n with
  | zero =>
    intro t ht
    have : T 0 t = Set.univ := by
      ext x; simp [T]
    rw [this, volume_pi, Measure.pi_univ]; simp
  | succ n ih =>
    intro t ht
    rw [T_succ_eq, (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).measure_preimage
      (measurableSet_S n t).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_S n t)]
    have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' S n t) =
        (Set.Ioo 0 t).indicator (fun u => ENNReal.ofReal (u ^ n / (Nat.factorial n))) u := by
      intro u
      by_cases hu : u ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem hu, ← ih u hu.1.le]
        congr 1
        ext y; simp [S, hu.1, hu.2]
      · rw [Set.indicator_of_notMem hu]
        have : Prod.mk u ⁻¹' S n t = ∅ := by
          ext y; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, -⟩; exact hu ⟨h1, h2⟩
        rw [this]; simp
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioo]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
      rw [intervalIntegral.integral_div, integral_pow]
      push_cast [Nat.factorial_succ]
      field_simp
      ring
    · exact (continuous_pow n |>.div_const _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun u hu => ?_)
      have := hu.1
      simp only [Pi.zero_apply]
      positivity

end F4


open MeasureTheory
open scoped ENNReal
open SortingCounterexamples.Optimal

namespace F4

noncomputable def pf {n : ℕ} (σ : Ranking n) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm

lemma pf_apply {n : ℕ} (σ : Ranking n) (x : Fin n → ℝ) (a : Fin n) : pf σ x a = x (σ a) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ (pf σ x) a
  rw [pf, MeasurableEquiv.apply_symm_apply] at h
  rw [pf]; exact h.symm

lemma pf_mp {n : ℕ} (σ : Ranking n) : MeasurePreserving (pf σ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm

lemma cell_eq {n : ℕ} (σ : Ranking n) : cell σ = pf σ ⁻¹' T n 1 := by
  ext x
  simp only [cell, T, Set.mem_ofPred_eq, Set.mem_preimage, pf_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i => h1 _, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have := h1 (σ.symm i); simpa using this

lemma measurableSet_cell {n : ℕ} (σ : Ranking n) : MeasurableSet (cell σ) := by
  rw [cell_eq]; exact (pf σ).measurable (measurableSet_T n 1)

theorem cell_volume' {n : ℕ} (σ : Ranking n) :
    volume (cell σ) = ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
  rw [cell_eq, (pf_mp σ).measure_preimage (measurableSet_T n 1).nullMeasurableSet,
    volume_T n 1 zero_le_one, one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]


lemma spacing_vol (m : ℕ) (a b : Fin (m + 1)) (hab : a.val + 1 = b.val) (s : ℝ) (hs : 0 ≤ s) :
    volume (T (m + 1) 1 ∩ {y | y b - y a ≤ s}) ≤
      ENNReal.ofReal s * ENNReal.ofReal (1 / (Nat.factorial m)) := by
  set a' : Fin m := ⟨a.val, by omega⟩ with ha'
  have hsa : b.succAbove a' = a := by
    rw [Fin.succAbove_of_castSucc_lt]
    · ext; simp [a']
    · rw [Fin.lt_def]; simp only [Fin.coe_castSucc, a']; omega
  let S' : Set (ℝ × (Fin m → ℝ)) := {p | p.2 ∈ T m 1 ∧ p.2 a' ≤ p.1 ∧ p.1 ≤ p.2 a' + s}
  have hS' : MeasurableSet S' := by
    apply measurableSet_setOfPred.2
    refine Measurable.and (measurableSet_setOfPred.1 (measurable_snd (measurableSet_T m 1))) ?_
    refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_le
      ((measurable_pi_apply a').comp measurable_snd) measurable_fst)) ?_
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_fst (by fun_prop))
  have hsub : T (m + 1) 1 ∩ {y | y b - y a ≤ s} ⊆
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) b) ⁻¹' S' := by
    rintro y ⟨⟨h1, h2⟩, h3⟩
    simp only [Set.mem_ofPred_eq] at h3
    simp only [S', T, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Set.mem_ofPred_eq, Fin.removeNth, hsa]
    refine ⟨⟨fun i => h1 _, fun i j hij => h2 _ _ (Fin.strictMono_succAbove b hij)⟩, ?_, ?_⟩
    · exact (h2 a b (by rw [Fin.lt_def]; omega)).le
    · linarith
  refine (measure_mono hsub).trans ?_
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) b).measure_preimage
    hS'.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hS']
  have hsec : ∀ z : Fin m → ℝ, volume ((fun x => (x, z)) ⁻¹' S') =
      (T m 1).indicator (fun _ => ENNReal.ofReal s) z := by
    intro z
    by_cases hz : z ∈ T m 1
    · rw [Set.indicator_of_mem hz]
      have : (fun x => (x, z)) ⁻¹' S' = Set.Icc (z a') (z a' + s) := by
        ext x; simp [S', hz]
      rw [this, Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hz]
      have : (fun x => (x, z)) ⁻¹' S' = ∅ := by
        ext x; simp [S', hz]
      rw [this]; simp
  simp_rw [hsec]
  rw [lintegral_indicator (measurableSet_T m 1), setLIntegral_const, volume_T m 1 zero_le_one, one_pow]

theorem spacing_bound' {n : ℕ} (σ : Ranking n) (a b : Fin n) (hab : a.val + 1 = b.val)
    (s : ℝ) (hs : 0 ≤ s) :
    cellUniform σ {x | x (σ b) - x (σ a) ≤ s} ≤ ENNReal.ofReal (n * s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := b.isLt; omega⟩
  unfold cellUniform
  rw [ProbabilityTheory.cond_apply (measurableSet_cell σ), cell_volume' σ, inv_inv]
  have hpre : cell σ ∩ {x | x (σ b) - x (σ a) ≤ s} =
      pf σ ⁻¹' (T (m + 1) 1 ∩ {y | y b - y a ≤ s}) := by
    rw [cell_eq]; ext x; simp [pf_apply]
  rw [hpre, (pf_mp σ).measure_preimage]
  swap
  · exact ((measurableSet_T _ 1).inter (measurableSet_le (by fun_prop) measurable_const)).nullMeasurableSet
  refine (mul_le_mul_right (spacing_vol m a b hab s hs) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ]; push_cast
  field_simp

end F4


open MeasureTheory
open scoped ENNReal
open SortingCounterexamples.Optimal

namespace F4

lemma pair_eq {n : ℕ} (s : ItemPair n) {i j : Fin n} (hi : i ∈ s.1) (hj : j ∈ s.1) (hij : i ≠ j) :
    s.1 = {i, j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [s.2, Finset.card_pair hij]

lemma gap_eq {n : ℕ} (π : Ranking n) (s : ItemPair n) {i j : Fin n} (hi : i ∈ s.1) (hj : j ∈ s.1)
    (hb : π.Before i j) (x : Fin n → ℝ) : gap π s x = x j - x i := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hb
  have hji : ¬ π.Before j i := fun h => lt_asymm hb h
  have hii : ∀ k, ¬ π.Before k k := fun k h => lt_irrefl _ h
  unfold gap
  rw [pair_eq s hi hj hij, Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij]
  simp [hb, hji, hii]

lemma exists_before {n : ℕ} (π : Ranking n) (s : ItemPair n) :
    ∃ i ∈ s.1, ∃ j ∈ s.1, π.Before i j := by
  obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 s.2
  have hu : u ∈ s.1 := by rw [hs]; simp
  have hv : v ∈ s.1 := by rw [hs]; simp
  have : π.symm u ≠ π.symm v := fun h => huv (π.symm.injective h)
  rcases lt_or_gt_of_ne this with h | h
  · exact ⟨u, hu, v, hv, h⟩
  · exact ⟨v, hv, u, hu, h⟩

lemma two_le {n : ℕ} (s : ItemPair n) : 2 ≤ n := by
  have := Finset.card_le_univ s.1; rw [s.2, Fintype.card_fin] at this; exact this

lemma cell_mono {n : ℕ} {σ : Ranking n} {x : Fin n → ℝ} (hx : x ∈ cell σ) {p q : Fin n}
    (h : p ≤ q) : x (σ p) ≤ x (σ q) := by
  rcases h.lt_or_eq with h | rfl
  · exact (hx.2 p q h).le
  · rfl

theorem lemma_4_4' (γ : ℝ) (hγ : 0 < γ) {n : ℕ} (σ π : Ranking n) (s : ItemPair n) :
    (Truthful π σ s →
      ∫⁻ x, ENNReal.ofReal (loss γ π s x) ∂(cellUniform σ) ≤ ENNReal.ofReal (1 / γ)) ∧
    (¬ Truthful π σ s →
      ∫⁻ x, ENNReal.ofReal (loss γ π s x) ∂(cellUniform σ) ≤ ENNReal.ofReal (1 + γ * n)) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast two_le s
  have hγn : 0 < γ * n := by positivity
  constructor
  · rintro ⟨i, hi, j, hj, hπ, hσ⟩
    set p := σ.symm j
    set q := σ.symm i
    have hpq : p < q := hσ
    have hb : p.val + 1 < n := by have := q.isLt; have : p.val < q.val := hpq; omega
    set b : Fin n := ⟨p.val + 1, hb⟩
    have hbq : b ≤ q := by rw [Fin.le_def]; show p.val + 1 ≤ q.val; exact hpq
    set c : ℝ := 1 / (γ * n)
    have hc : 0 ≤ c := by positivity
    have hpt : ∀ᵐ x ∂(cellUniform σ), ENNReal.ofReal (loss γ π s x) ≤
        {x : Fin n → ℝ | x (σ b) - x (σ p) ≤ c}.indicator 1 x := by
      apply ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_cell σ)
      intro x hx
      have hxi : x (σ q) = x i := by simp [q]
      have hxj : x (σ p) = x j := by simp [p]
      have h1 : x (σ b) ≤ x i := hxi ▸ cell_mono hx hbq
      have h2 : x j < x i := by rw [← hxi, ← hxj]; exact hx.2 p q hpq
      have hl : loss γ π s x = max (1 + γ * n * (x j - x i)) 0 := by
        rw [loss, gap_eq π s hi hj hπ]
      by_cases hin : x (σ b) - x (σ p) ≤ c
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin n → ℝ | x (σ b) - x (σ p) ≤ c} from hin), Pi.one_apply, ENNReal.ofReal_le_one, hl]
        apply max_le _ zero_le_one
        have : γ * n * (x j - x i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγn.le (by linarith)
        linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin n → ℝ | x (σ b) - x (σ p) ≤ c} from hin), hl]
        push Not at hin
        have : 1 + γ * n * (x j - x i) ≤ 0 := by
          have h3 : c < x i - x j := by rw [hxj] at hin; linarith
          have h4 : γ * n * c = 1 := by simp only [c]; field_simp
          nlinarith
        simp [max_eq_right this]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
    refine (spacing_bound' σ p b rfl c hc).trans (le_of_eq ?_)
    congr 1; simp only [c]; field_simp
  · intro _
    obtain ⟨i, hi, j, hj, hπ⟩ := exists_before π s
    have hpt : ∀ᵐ x ∂(cellUniform σ), ENNReal.ofReal (loss γ π s x) ≤ ENNReal.ofReal (1 + γ * n) := by
      apply ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_cell σ)
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      rw [loss, gap_eq π s hi hj hπ]
      have := hx.1 i; have := hx.1 j
      apply max_le _ (by positivity)
      have : γ * n * (x j - x i) ≤ γ * n * 1 := mul_le_mul_of_nonneg_left (by linarith) hγn.le
      linarith
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const]
    have hne : volume (cell σ) ≠ 0 := by rw [cell_volume']; simp
    have hfin : volume (cell σ) ≠ ∞ := by rw [cell_volume']; simp [Nat.factorial_ne_zero]
    have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne hfin
    unfold cellUniform
    rw [measure_univ, mul_one]

end F4


open SortingCounterexamples.Optimal
theorem solution (γ : ℝ) (hγ : 0 < γ) {n : ℕ} (σ π : Ranking n) (s : ItemPair n) :
    (Truthful π σ s →
      ∫⁻ x, ENNReal.ofReal (loss γ π s x) ∂(cellUniform σ) ≤ ENNReal.ofReal (1 / γ)) ∧
    (¬ Truthful π σ s →
      ∫⁻ x, ENNReal.ofReal (loss γ π s x) ∂(cellUniform σ) ≤ ENNReal.ofReal (1 + γ * n)) :=
  F4.lemma_4_4' γ hγ σ π s
