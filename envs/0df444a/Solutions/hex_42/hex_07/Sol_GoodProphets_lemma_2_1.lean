-- Prove2me | solution 1 for GoodProphets.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:56:52.078082+00:00
-- url     : https://prove2.me/submissions/3d8bc354-69fc-4e44-b7a4-75e760d98999

import Mathlib
import Definitions.hex_2f.hex_57.Def_GoodProphets_seqProb

open MeasureTheory ProbabilityTheory Real GoodProphets

lemma gp21_bern_mgf (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℝ) :
    p * exp (l * (1 - p)) + (1 - p) * exp (l * (-p)) ≤ exp (l ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp
  have hb : ∀ᵐ ω ∂μ, (id ω : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_iff]
    simp [μ]
  have hint : μ[id] = p := by
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp [h0]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  have H := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hb).mgf_le l
  rw [hint] at H
  have hm : mgf (fun ω => id ω - p) μ l = p * exp (l * (1 - p)) + (1 - p) * exp (l * (-p)) := by
    unfold mgf
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp [h0, h1]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hm] at H
  refine H.trans (le_of_eq ?_)
  congr 1
  simp
  ring

lemma gp21_card (T t : ℕ) : (Finset.univ.filter fun i : Fin T => t ≤ (i : ℕ)).card = T - t := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin T => t ≤ (i : ℕ)).map Fin.valEmbedding =
      Finset.Ico t T := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [this, Nat.card_Ico]

open Classical in
lemma gp21_seqProb_eq {k T : ℕ} (p : Fin k → ℝ) (E : (Fin T → Fin k) → Prop) :
    seqProb p E = ∑ θs, if E θs then ∏ i, p (θs i) else 0 := by
  unfold seqProb; rw [Finset.sum_filter]

lemma gp21_total {k T : ℕ} (p : Fin k → ℝ) (hp1 : ∑ θ, p θ = 1) :
    ∑ θs : Fin T → Fin k, ∏ i, p (θs i) = 1 := by
  rw [← Fintype.prod_sum (fun _ j => p j)]; simp [hp1]

lemma gp21_le_one {k T : ℕ} (p : Fin k → ℝ) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (E : (Fin T → Fin k) → Prop) : seqProb p E ≤ 1 := by
  classical
  rw [gp21_seqProb_eq, ← gp21_total (T := T) p hp1]
  refine Finset.sum_le_sum fun θs _ => ?_
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun i _ => hp0 _

lemma gp21_mgf {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (T t : ℕ) (θ : Fin k) (l : ℝ) :
    ∑ θs : Fin T → Fin k, (∏ i, p (θs i)) *
        exp (l * ((countAfter θs t θ : ℝ) - ((T - t : ℕ) : ℝ) * p θ)) ≤
      exp (l ^ 2 / 8) ^ (T - t) := by
  classical
  set g : Fin T → Fin k → ℝ := fun i j =>
    if t ≤ (i : ℕ) then l * ((if j = θ then 1 else 0) - p θ) else 0 with hg
  have hD : ∀ θs : Fin T → Fin k,
      l * ((countAfter θs t θ : ℝ) - ((T - t : ℕ) : ℝ) * p θ) = ∑ i, g i (θs i) := by
    intro θs
    have h1 : (countAfter θs t θ : ℝ) = ∑ i : Fin T, if t ≤ (i : ℕ) ∧ θs i = θ then 1 else 0 := by
      unfold countAfter; rw [Finset.card_filter]; push_cast; rfl
    have h2 : ((T - t : ℕ) : ℝ) = ∑ i : Fin T, if t ≤ (i : ℕ) then 1 else 0 := by
      rw [← gp21_card T t, Finset.card_filter]; push_cast; rfl
    rw [h1, h2, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]
    by_cases hi : t ≤ (i : ℕ) <;> by_cases hj : θs i = θ <;> simp [hi, hj]
  have hB : ∀ i : Fin T, ∑ j, p j * exp (g i j) =
      if t ≤ (i : ℕ) then p θ * exp (l * (1 - p θ)) + (1 - p θ) * exp (l * (-p θ)) else 1 := by
    intro i
    by_cases hi : t ≤ (i : ℕ)
    · simp only [hg, hi, if_true]
      rw [Fintype.sum_eq_add_sum_compl θ]
      have hc : ∑ j ∈ ({θ}ᶜ : Finset (Fin k)), p j = 1 - p θ := by
        rw [← hp1, Fintype.sum_eq_add_sum_compl θ]; ring
      rw [show (1 - p θ) * exp (l * (-p θ)) = ∑ j ∈ ({θ}ᶜ : Finset (Fin k)), p j * exp (l * (-p θ))
        by rw [← hc, Finset.sum_mul]]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ θ := by simpa using hj
        simp [this]
    · simp [hg, hi, hp1]
  calc ∑ θs : Fin T → Fin k, (∏ i, p (θs i)) *
        exp (l * ((countAfter θs t θ : ℝ) - ((T - t : ℕ) : ℝ) * p θ))
      = ∑ θs : Fin T → Fin k, ∏ i, (p (θs i) * exp (g i (θs i))) := by
        refine Finset.sum_congr rfl fun θs _ => ?_
        rw [hD, Real.exp_sum, Finset.prod_mul_distrib]
    _ = ∏ i : Fin T, ∑ j, p j * exp (g i j) := (Fintype.prod_sum (fun i j => p j * exp (g i j))).symm
    _ ≤ ∏ i : Fin T, if t ≤ (i : ℕ) then exp (l ^ 2 / 8) else 1 := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
        · exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (exp_pos _).le
        · rw [hB]
          split_ifs
          · exact gp21_bern_mgf _ (hp0 θ) (by
              rw [← hp1]; exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ θ)) l
          · exact le_rfl
    _ = exp (l ^ 2 / 8) ^ (T - t) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, gp21_card]

lemma gp21_tail {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (T t : ℕ) (θ : Fin k) (c l s : ℝ) (hl : 0 ≤ l) (hc : c ^ 2 = 1) :
    seqProb p (fun θs : Fin T → Fin k =>
        s ≤ c * ((countAfter θs t θ : ℝ) - ((T - t : ℕ) : ℝ) * p θ)) ≤
      exp (-(l * s)) * exp (l ^ 2 / 8) ^ (T - t) := by
  classical
  rw [gp21_seqProb_eq]
  have hm := gp21_mgf p hp0 hp1 T t θ (l * c)
  rw [mul_pow, hc, mul_one] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θs _ => ?_
  have hw : 0 ≤ ∏ i, p (θs i) := Finset.prod_nonneg fun i _ => hp0 _
  split_ifs with h
  · rw [mul_left_comm, ← exp_add]
    refine le_mul_of_one_le_right hw (one_le_exp ?_)
    nlinarith
  · exact mul_nonneg (exp_pos _).le (mul_nonneg hw (exp_pos _).le)

theorem solution {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (T t : ℕ) (ht : t ≤ T) (α : ℝ) :
    seqProb p (fun θs : Fin T → Fin k => ∃ θ,
        Real.sqrt (α * ((T - t : ℕ) : ℝ) * Real.log ((T - t : ℕ) : ℝ)) <
          |(countAfter θs t θ : ℝ) - ((T - t : ℕ) : ℝ) * p θ|) ≤
      2 * k * ((T - t : ℕ) : ℝ) ^ (-2 * α) := by
  classical
  set n : ℕ := T - t with hn
  have hk : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hp1
    · exact_mod_cast h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- no arrivals after `t`: the event is empty
    have hE : seqProb p (fun θs : Fin T → Fin k => ∃ θ,
        Real.sqrt (α * (n : ℝ) * Real.log (n : ℝ)) <
          |(countAfter θs t θ : ℝ) - (n : ℝ) * p θ|) = 0 := by
      rw [gp21_seqProb_eq]
      refine Finset.sum_eq_zero fun θs _ => ?_
      rw [if_neg]
      rintro ⟨θ, hθ⟩
      have : countAfter θs t θ = 0 := by
        unfold countAfter
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi; have := i.2; omega
      rw [this, h0] at hθ
      simp at hθ
    rw [hE]
    have : (0 : ℝ) ≤ (n : ℝ) ^ (-2 * α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hpos
  have hrpow : (n : ℝ) ^ (-2 * α) = exp (-2 * (α * Real.log n)) := by
    rw [Real.rpow_def_of_pos hnR]; ring_nf
  by_cases ha : α * Real.log n ≤ 0
  · calc _ ≤ (1 : ℝ) := gp21_le_one p hp0 hp1 _
      _ ≤ 2 * k * (n : ℝ) ^ (-2 * α) := by
        rw [hrpow]
        have : 1 ≤ exp (-2 * (α * Real.log n)) := one_le_exp (by linarith)
        nlinarith
  push Not at ha
  set s := Real.sqrt (α * (n : ℝ) * Real.log (n : ℝ)) with hs
  have hs2 : s ^ 2 = α * n * Real.log n := by
    rw [hs, Real.sq_sqrt]; nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set l : ℝ := 4 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  have hkey : exp (-(l * s)) * exp (l ^ 2 / 8) ^ n = (n : ℝ) ^ (-2 * α) := by
    rw [← Real.exp_nat_mul, ← exp_add, hrpow]
    congr 1
    rw [hl]
    field_simp
    nlinarith [hs2]
  have hθ : ∀ θ : Fin k, seqProb p (fun θs : Fin T → Fin k =>
      s < |(countAfter θs t θ : ℝ) - (n : ℝ) * p θ|) ≤ 2 * (n : ℝ) ^ (-2 * α) := by
    intro θ
    have h1 := gp21_tail p hp0 hp1 T t θ 1 l s hl0 (by norm_num)
    have h2 := gp21_tail p hp0 hp1 T t θ (-1) l s hl0 (by norm_num)
    rw [← hn, hkey] at h1 h2
    rw [gp21_seqProb_eq] at h1 h2 ⊢
    refine le_trans ?_ (le_trans (add_le_add h1 h2) (le_of_eq (by ring)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θs _ => ?_
    have hw : 0 ≤ ∏ i, p (θs i) := Finset.prod_nonneg fun i _ => hp0 _
    by_cases h : s < |(countAfter θs t θ : ℝ) - (n : ℝ) * p θ|
    · rw [if_pos h]
      rcases lt_abs.1 h with h' | h'
      · rw [if_pos (by linarith)]
        split_ifs <;> linarith
      · rw [if_pos (show s ≤ -1 * ((countAfter θs t θ : ℝ) - (n : ℝ) * p θ) by linarith)]
        split_ifs <;> linarith
    · rw [if_neg h]
      split_ifs <;> linarith
  calc _ ≤ ∑ θ : Fin k, seqProb p (fun θs : Fin T → Fin k =>
        s < |(countAfter θs t θ : ℝ) - (n : ℝ) * p θ|) := by
        simp only [gp21_seqProb_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun θs _ => ?_
        have hw : 0 ≤ ∏ i, p (θs i) := Finset.prod_nonneg fun i _ => hp0 _
        split_ifs with h
        · obtain ⟨θ, hθ⟩ := h
          refine le_trans ?_ (Finset.single_le_sum (f := fun θ =>
            if s < |(countAfter θs t θ : ℝ) - (n : ℝ) * p θ| then ∏ i, p (θs i) else 0)
            (fun θ _ => by positivity) (Finset.mem_univ θ))
          simp [hθ]
        · exact Finset.sum_nonneg fun θ _ => by positivity
    _ ≤ ∑ _θ : Fin k, 2 * (n : ℝ) ^ (-2 * α) := Finset.sum_le_sum fun θ _ => hθ θ
    _ = 2 * k * (n : ℝ) ^ (-2 * α) := by simp; ring
