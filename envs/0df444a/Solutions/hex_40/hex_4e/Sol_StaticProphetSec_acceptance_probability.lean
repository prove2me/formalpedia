-- Prove2me | solution 1 for StaticProphetSec.acceptance_probability
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T18:25:52.500484+00:00
-- url     : https://prove2.me/submissions/e3f966bf-6744-4d27-96f5-6084537cee0b

import Mathlib
import Definitions.hex_7e.hex_ac.Def_StaticProphetSec_accepted
import Definitions.hex_a5.hex_b9.Def_StaticProphetSec_coinProb
import Definitions.hex_a5.hex_bd.Def_StaticProphetSec_performance

open MeasureTheory StaticProphetSec
open scoped ENNReal Nat

private def accStep {n : ℕ} (k : ℕ) (E : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (m : Fin n) : Finset (Fin n) :=
  if σ m ∈ E ∧ S.card < k then insert (σ m) S else S

private lemma foldl_accStep_subset_and_card {n : ℕ} (k : ℕ) (E : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) (S : Finset (Fin n))
    (hnd : l.Nodup) (hSE : S ⊆ E) (hSk : S.card ≤ k) (hdisj : ∀ m ∈ l, σ m ∉ S) :
    l.foldl (accStep k E σ) S ⊆ E ∧
    (l.foldl (accStep k E σ) S).card =
      min k (S.card + (l.filter fun m => decide (σ m ∈ E)).length) := by
  induction l generalizing S with
  | nil =>
    simp [hSE, Nat.min_eq_right hSk]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_tl, hnd_tl⟩
    have ha_not_S : σ a ∉ S := hdisj a (List.mem_cons_self ..)
    have htl_not_S : ∀ m ∈ tl, σ m ∉ S := fun m hm => hdisj m (List.mem_cons_of_mem a hm)
    simp only [List.foldl_cons]
    let S' := accStep k E σ S a
    have hS'_sub : S' ⊆ E := by
      dsimp only [S', accStep]
      split_ifs with h
      · exact Finset.insert_subset h.1 hSE
      · exact hSE
    have hS'_card_le : S'.card ≤ k := by
      dsimp only [S', accStep]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem ha_not_S]
        exact h.2
      · exact hSk
    have hS'_disj : ∀ m ∈ tl, σ m ∉ S' := by
      intro m hm
      dsimp only [S', accStep]
      split_ifs with h
      · rw [Finset.mem_insert]
        push Not
        exact ⟨fun heq => ha_tl (σ.injective heq ▸ hm), htl_not_S m hm⟩
      · exact htl_not_S m hm
    rcases ih S' hnd_tl hS'_sub hS'_card_le hS'_disj with ⟨hsub, hcard⟩
    refine ⟨hsub, ?_⟩
    rw [hcard, List.filter_cons]
    by_cases haE : σ a ∈ E
    · simp only [haE, decide_true, ↓reduceIte, List.length_cons]
      dsimp only [S', accStep]
      by_cases hlt : S.card < k
      · simp only [haE, hlt, and_self, ↓reduceIte, Finset.card_insert_of_notMem ha_not_S]
        omega
      · simp only [haE, hlt, and_false, ↓reduceIte]
        omega
    · simp only [haE, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [S', accStep]
      simp only [haE, false_and, ↓reduceIte]

private lemma acceptedFrom_subset_and_card {n : ℕ} (k : ℕ) (E : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    acceptedFrom k E σ ⊆ E ∧ (acceptedFrom k E σ).card = min k E.card := by
  have h := foldl_accStep_subset_and_card k E σ (List.finRange n) ∅
    (List.nodup_finRange n) (Finset.empty_subset E) (Nat.zero_le k) (by simp)
  change acceptedFrom k E σ ⊆ E ∧
    (acceptedFrom k E σ).card =
      min k (0 + ((List.finRange n).filter fun m => decide (σ m ∈ E)).length) at h
  refine ⟨h.1, ?_⟩
  rw [h.2, zero_add]
  congr 1
  have hnd : ((List.finRange n).filter fun m => decide (σ m ∈ E)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.finRange n).filter fun m => decide (σ m ∈ E)).toFinset =
      Finset.univ.filter (fun m : Fin n => σ m ∈ E) := by
    ext m
    simp
  rw [hset]
  exact Finset.card_bij (fun m _ => σ m)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
    (fun _ _ _ _ h => σ.injective h)
    (fun x hx => ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩)

private lemma foldl_accStep_perm {n : ℕ} (k : ℕ) (E : Finset (Fin n))
    (τ σ : Equiv.Perm (Fin n)) (hτ : ∀ x, τ x ∈ E ↔ x ∈ E)
    (l : List (Fin n)) (S : Finset (Fin n)) :
    l.foldl (accStep k E (τ * σ)) (S.image τ) = (l.foldl (accStep k E σ) S).image τ := by
  induction l generalizing S with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have hstep : accStep k E (τ * σ) (S.image τ) a = (accStep k E σ S a).image τ := by
      simp only [accStep, Equiv.Perm.coe_mul, Function.comp_apply, hτ,
        Finset.card_image_of_injective _ τ.injective]
      split_ifs
      · rw [Finset.image_insert]
      · rfl
    rw [hstep, ih]

private lemma acceptedFrom_perm {n : ℕ} (k : ℕ) (E : Finset (Fin n))
    (τ σ : Equiv.Perm (Fin n)) (hτ : ∀ x, τ x ∈ E ↔ x ∈ E) :
    acceptedFrom k E (τ * σ) = (acceptedFrom k E σ).image τ := by
  have h := foldl_accStep_perm k E τ σ hτ (List.finRange n) ∅
  rw [Finset.image_empty] at h
  exact h

private lemma card_filter_acceptedFrom_eq {n : ℕ} (k : ℕ) (E : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ E) (hj : j ∈ E) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => j ∈ acceptedFrom k E σ).card := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hτ : ∀ x, τ x ∈ E ↔ x ∈ E := by
    intro x
    by_cases hxi : x = i
    · subst hxi; simp [τ, hi, hj]
    · by_cases hxj : x = j
      · subst hxj; simp [τ, hi, hj]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [acceptedFrom_perm k E τ σ hτ, Finset.mem_image]
    exact ⟨i, hσ.2, Equiv.swap_apply_left i j⟩
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    rw [Finset.mem_filter] at hσ' ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hτinv : ∀ x, τ⁻¹ x ∈ E ↔ x ∈ E := by
      intro x
      simpa [τ] using hτ x
    have : τ⁻¹ * σ' = τ * σ' := by simp [τ]
    rw [this, acceptedFrom_perm k E τ σ' hτ, Finset.mem_image]
    exact ⟨j, hσ'.2, Equiv.swap_apply_right i j⟩

private lemma acceptance_prob_combinatorial {n : ℕ} (k : ℕ) (E : Finset (Fin n)) (i : Fin n) :
    (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ).card : ℕ) : ℝ)
        / (n ! : ℝ) =
      if i ∈ E then min 1 ((k : ℝ) / (E.card : ℝ)) else 0 := by
  by_cases hi : i ∈ E
  · simp only [hi, ↓reduceIte]
    have hdouble :
        E.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ).card =
        n ! * min k E.card := by
      have h1 : E.card *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ).card =
          ∑ j ∈ E,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => j ∈ acceptedFrom k E σ).card := by
        rw [Finset.sum_congr rfl (fun j hj => (card_filter_acceptedFrom_eq k E hi hj).symm),
          Finset.sum_const, smul_eq_mul]
      rw [h1]
      have h2 : ∑ j ∈ E,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => j ∈ acceptedFrom k E σ).card =
          ∑ σ : Equiv.Perm (Fin n), (acceptedFrom k E σ).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (acceptedFrom_subset_and_card k E σ).1]
      rw [h2]
      simp_rw [(acceptedFrom_subset_and_card k E _).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    have hcast : (E.card : ℝ) *
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ).card : ℕ) : ℝ) =
        (n ! : ℝ) * ((min k E.card : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    have hEpos : (0 : ℝ) < (E.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    have hnfac : (0 : ℝ) < (n ! : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    rw [div_eq_iff hnfac.ne']
    have hmin : ((min k E.card : ℕ) : ℝ) = (E.card : ℝ) * min 1 ((k : ℝ) / (E.card : ℝ)) := by
      rw [Nat.cast_min, mul_min_of_nonneg _ _ hEpos.le, mul_one, mul_div_cancel₀ _ hEpos.ne',
        min_comm]
    rw [hmin] at hcast
    nlinarith
  · simp only [hi, ↓reduceIte]
    have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ acceptedFrom k E σ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hmem
      exact hi ((acceptedFrom_subset_and_card k E σ).1 hmem)
    simp [hempty]

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0)
    (t p : ℝ) (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (V : Fin n → ℝ) (B : Fin n → Bool) (i : Fin n),
      (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ accepted k t V B σ).card : ℕ) : ℝ)
          / (n ! : ℝ) =
        if i ∈ eligibleSet t V B then min 1 ((k : ℝ) / (demand t V B : ℝ)) else 0) ∧
    performance k μ t p =
      ∫⁻ V, ∑ B : Fin n → Bool, coinProb p B * ∑ i, ENNReal.ofReal (V i) *
        (if i ∈ eligibleSet t V B then
          ENNReal.ofReal (min 1 ((k : ℝ) / (demand t V B : ℝ))) else 0) ∂Measure.pi μ := by
  have hpart1 : ∀ (V : Fin n → ℝ) (B : Fin n → Bool) (i : Fin n),
      (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ accepted k t V B σ).card : ℕ) : ℝ)
          / (n ! : ℝ) =
        if i ∈ eligibleSet t V B then min 1 ((k : ℝ) / (demand t V B : ℝ)) else 0 := by
    intro V B i
    exact acceptance_prob_combinatorial k (eligibleSet t V B) i
  refine ⟨hpart1, ?_⟩
  unfold performance
  congr 1
  ext V
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  have hswap :
      ∑ σ : Equiv.Perm (Fin n), ∑ i ∈ accepted k t V B σ, ENNReal.ofReal (V i) =
      ∑ i : Fin n, ENNReal.ofReal (V i) *
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ accepted k t V B σ).card : ℝ≥0∞) := by
    trans ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
        if i ∈ accepted k t V B σ then ENNReal.ofReal (V i) else 0
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm (n ! : ℝ≥0∞)⁻¹, mul_assoc]
  congr 1
  have hfrac :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => i ∈ accepted k t V B σ).card : ℝ≥0∞) *
        (n ! : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal
        ((((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            i ∈ accepted k t V B σ).card : ℕ) : ℝ) / (n ! : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos n),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
  rw [mul_comm, hfrac, hpart1 V B i]
  split_ifs <;> simp
