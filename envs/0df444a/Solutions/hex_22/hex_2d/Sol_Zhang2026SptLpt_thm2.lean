-- Prove2me | solution 1 for Zhang2026SptLpt.thm2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T16:25:07.711659+00:00
-- url     : https://prove2.me/submissions/2a4226a6-51b8-4e9f-8224-ddda9a0da5a0

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Theorems.hex_52.hex_9f.Thm_Zhang2026SptLpt_poaTwo_eq_min
import Mathlib

open Finset Zhang2026SptLpt

namespace ZSL26T2

/-! ### General helpers -/

theorem before_le {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (h : ℕ) (σ : Fin n → Fin m)
    (i : Fin m) (j : Fin n) :
    before p h σ i j ≤ ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ j), p k := by
  unfold before
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp k)
  intro k; simp only [mem_filter, mem_univ, true_and]; tauto

theorem sum_machines_filter_ne {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : Fin n) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ t), p k = ∑ k, p k - p t := by
  simp_rw [sum_filter]
  rw [sum_comm]
  have : ∀ k : Fin n, (∑ i : Fin m, if σ k = i ∧ k ≠ t then p k else 0) =
      if k ≠ t then p k else 0 := by
    intro k
    by_cases hk : k = t
    · simp [hk]
    · simp [hk]
  simp_rw [this]
  rw [← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ t)]

theorem sum_machines_filter {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i), p k = ∑ k, p k := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

theorem load_le_sched {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (i : Fin m) (hn : 0 < n) :
    ∑ k ∈ univ.filter (fun k => x.1 k = i), p k ≤ s i * ⨆ j, schedCompl p s x j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : BddAbove (Set.range (fun j => schedCompl p s x j)) :=
    Set.finite_range _ |>.bddAbove
  have hsc_nonneg : ∀ j, 0 ≤ schedCompl p s x j := fun j =>
    div_nonneg (sum_nonneg (fun k _ => hp k)) (hs _).le
  rcases (univ.filter (fun k => x.1 k = i)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, sum_empty]
    exact mul_nonneg (hs i).le ((hsc_nonneg ⟨0, hn⟩).trans (le_ciSup hbdd _))
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun k => x.2 k) hne
    simp only [mem_filter, mem_univ, true_and] at hj
    have hfil : univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j) =
        univ.filter (fun k => x.1 k = i) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, hj]
      constructor
      · exact fun h => h.1
      · intro hk
        exact ⟨hk, hmax k (by simpa using hk)⟩
    have hle : schedCompl p s x j ≤ ⨆ j, schedCompl p s x j := le_ciSup hbdd j
    have hval : schedCompl p s x j = (∑ k ∈ univ.filter (fun k => x.1 k = i), p k) / s i := by
      unfold schedCompl; rw [hfil, hj]
    rw [hval, div_le_iff₀ (hs i)] at hle
    linarith [mul_comm (s i) (⨆ j, schedCompl p s x j)]

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · left; rfl
  · right; rfl
  · omega

/-! ### Upper bound -/

theorem upper (s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₁₂ : s₁ ≤ s₂) :
    UpperCmax ![s₁, s₂] 1 (poaTwo (s₂ / s₁)) := by
  intro n p hp σ hσ
  have hp0 : ∀ j, 0 ≤ p j := fun j => (hp j).le
  have h₂ : 0 < s₂ := lt_of_lt_of_le h₁ h₁₂
  have hs : ∀ i, 0 < (![s₁, s₂] : Fin 2 → ℝ) i := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · simpa using h₁
    · simpa using h₂
  set v := s₂ / s₁ with hv
  have hv1 : 1 ≤ v := by rw [hv, le_div_iff₀ h₁]; linarith
  have hvs : v * s₁ = s₂ := by rw [hv]; field_simp
  have hc := poaTwo_eq_min v hv1
  have hc1 : 1 ≤ poaTwo v := by
    rw [hc]
    apply le_min
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [le_div_iff₀ (by linarith)]; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    unfold makespan optMakespan
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun j => compl p ![s₁, s₂] 1 σ j)
  unfold makespan
  rw [← ht]
  set R := compl p ![s₁, s₂] 1 σ t with hRdef
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite
    (f := fun x : (Fin n → Fin 2) × Equiv.Perm (Fin n) => ⨆ j, schedCompl p ![s₁, s₂] x j)
  unfold optMakespan
  rw [← hx]
  set M := ⨆ j, schedCompl p ![s₁, s₂] x j with hMdef
  have hL : ∀ i, ∑ k ∈ univ.filter (fun k => x.1 k = i), p k ≤ ![s₁, s₂] i * M :=
    fun i => load_le_sched p hp0 _ hs x i hn
  have hL0 : ∑ k ∈ univ.filter (fun k => x.1 k = 0), p k ≤ s₁ * M := by simpa using hL 0
  have hL1 : ∑ k ∈ univ.filter (fun k => x.1 k = 1), p k ≤ s₂ * M := by simpa using hL 1
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑ k ∈ univ.filter (fun k => x.1 k = 0), p k := sum_nonneg fun k _ => hp0 k
    nlinarith
  have hP : ∑ k, p k ≤ (s₁ + s₂) * M := by
    rw [← sum_machines_filter p x.1, Fin.sum_univ_two]
    linarith
  -- jobs larger than `s₁ M` must run on the fast machine in the optimum
  have hbig : ∀ k, s₁ * M < p k → x.1 k = 1 := by
    intro k hk
    rcases fin2_cases (x.1 k) with h0 | h1
    · have : p k ≤ ∑ k' ∈ univ.filter (fun k' => x.1 k' = 0), p k' :=
        single_le_sum (f := p) (fun _ _ => hp0 _) (by simp [h0])
      linarith
    · exact h1
  have hbigsum : ∀ T : Finset (Fin n), (∀ k ∈ T, s₁ * M < p k) → ∑ k ∈ T, p k ≤ s₂ * M := by
    intro T hT
    calc ∑ k ∈ T, p k ≤ ∑ k ∈ univ.filter (fun k => x.1 k = 1), p k :=
          sum_le_sum_of_subset_of_nonneg
            (fun k hk => by simp [hbig k (hT k hk)]) (fun _ _ _ => hp0 _)
      _ ≤ s₂ * M := hL1
  -- equilibrium inequalities at the critical job `t`
  set Q0 := before p 1 σ 0 t with hQ0
  set Q1 := before p 1 σ 1 t with hQ1def
  have hs0 : (![s₁, s₂] : Fin 2 → ℝ) 0 = s₁ := rfl
  have hs1 : (![s₁, s₂] : Fin 2 → ℝ) 1 = s₂ := rfl
  have hNE0 : s₁ * R ≤ p t + Q0 := by
    have := hσ t 0
    rw [hs0, le_div_iff₀ h₁] at this
    linarith
  have hNE1 : s₂ * R ≤ p t + Q1 := by
    have := hσ t 1
    rw [hs1, le_div_iff₀ h₂] at this
    linarith
  set F1 := univ.filter (fun k => σ k = 1 ∧ k ≠ t ∧ prec p 1 (1 : Fin 2) k t) with hF1
  have hQ1F : Q1 = ∑ k ∈ F1, p k := rfl
  have hF1ge : ∀ k ∈ F1, p t ≤ p k := by
    intro k hk
    have hk' := (mem_filter.1 hk).2.2.2
    unfold prec at hk'
    rw [if_neg (by decide)] at hk'
    rcases hk' with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  have hQ1alt : 0 < Q1 → p t ≤ Q1 := by
    intro hpos
    rcases F1.eq_empty_or_nonempty with he | ⟨k, hk⟩
    · rw [hQ1F, he, sum_empty] at hpos; exact absurd hpos (lt_irrefl _)
    · rw [hQ1F]
      exact (hF1ge k hk).trans (single_le_sum (f := p) (fun _ _ => hp0 _) hk)
  by_contra hcon
  push Not at hcon
  have hRM : M < R := lt_of_le_of_lt (le_mul_of_one_le_left hM0 hc1) hcon
  -- Lemma 4: the critical job is small
  have hpt : p t ≤ s₁ * M := by
    by_contra hbad
    push Not at hbad
    have hT := hbigsum (insert t F1) (by
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · exact hbad
      · exact lt_of_lt_of_le hbad (hF1ge k hk))
    rw [sum_insert (by simp [hF1])] at hT
    have h3 : s₂ * R ≤ s₂ * M := by rw [← hQ1F] at hT; linarith
    have := le_of_mul_le_mul_left h3 h₂
    linarith
  have hPdec : p t + Q0 + Q1 ≤ ∑ k, p k := by
    have := sum_machines_filter_ne p σ t
    rw [Fin.sum_univ_two] at this
    have h0 := before_le p hp0 1 σ 0 t
    have h1 := before_le p hp0 1 σ 1 t
    linarith
  have hs2M : s₁ * M ≤ s₂ * M := mul_le_mul_of_nonneg_right h₁₂ hM0
  have hs2R : s₂ * M < s₂ * R := mul_lt_mul_of_pos_left hRM h₂
  have hcompl : R = (p t + before p 1 σ (σ t) t) / ![s₁, s₂] (σ t) := rfl
  have key : s₁ * R + s₂ * R / 2 ≤ (s₁ + s₂) * M ∧ (s₁ + s₂) * R - p t ≤ (s₁ + s₂) * M := by
    rcases fin2_cases (σ t) with h0 | h1
    · have hR : s₁ * R = p t + Q0 := by
        rw [hcompl, h0, hs0]
        field_simp
        rw [hQ0]
      have hQ1pos : 0 < Q1 := by linarith
      have hQ1ge := hQ1alt hQ1pos
      constructor <;> linarith
    · have hR : s₂ * R = p t + Q1 := by
        rw [hcompl, h1, hs1]
        field_simp
        rw [hQ1def]
      have hQ1pos : 0 < Q1 := by linarith
      have hQ1ge := hQ1alt hQ1pos
      constructor <;> linarith
  apply absurd hcon
  push Not
  rw [hc, min_mul_of_nonneg _ _ hM0]
  rw [← hvs] at key
  apply le_min
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : s₁ * (R * (v + 2)) ≤ s₁ * (2 * (v + 1) * M) := by linarith [key.1]
    exact le_of_mul_le_mul_left this h₁
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h4 : s₁ * (R * (v + 1)) ≤ s₁ * ((v + 2) * M) := by linarith [key.2]
    exact le_of_mul_le_mul_left h4 h₁

end ZSL26T2

namespace ZSL26T2L

theorem lower_of_instance {n : ℕ} (s : Fin 2 → ℝ) (hs : ∀ i, 0 < s i) (c : ℝ) (hc : 0 < c)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (σ : Fin n → Fin 2) (hNE : IsNE p s 1 σ)
    (t : Fin n) (hct : c ≤ compl p s 1 σ t)
    (τ : Fin n → Fin 2) (hload : ∀ i, ∑ k ∈ univ.filter (fun k => τ k = i), p k ≤ s i) :
    LowerCmax s 1 c := by
  intro ε hε
  refine ⟨n, p, hp, σ, hNE, ?_⟩
  have : Nonempty (Fin n) := ⟨t⟩
  have hp0 : ∀ j, 0 ≤ p j := fun j => (hp j).le
  have hsc_nonneg : ∀ y j, 0 ≤ schedCompl p s y j := fun y j =>
    div_nonneg (sum_nonneg (fun k _ => hp0 k)) (hs _).le
  have hx1 : ⨆ j, schedCompl p s (τ, Equiv.refl _) j ≤ 1 := by
    apply ciSup_le
    intro j
    unfold schedCompl
    rw [div_le_one (hs _)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp0 k)) (hload (τ j))
    intro k
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => h.1
  have hsup0 : ∀ y : (Fin n → Fin 2) × Equiv.Perm (Fin n), 0 ≤ ⨆ j, schedCompl p s y j :=
    fun y => le_trans (hsc_nonneg y t) (le_ciSup (Set.finite_range _).bddAbove t)
  have hbdd : BddBelow (Set.range
      (fun y : (Fin n → Fin 2) × Equiv.Perm (Fin n) => ⨆ j, schedCompl p s y j)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hsup0 y
  have hopt1 : optMakespan p s ≤ 1 := le_trans (ciInf_le hbdd (τ, Equiv.refl _)) hx1
  have hopt0 : 0 ≤ optMakespan p s := le_ciInf hsup0
  have hmk : c ≤ makespan p s 1 σ := le_trans hct (le_ciSup (Set.finite_range _).bddAbove t)
  rcases hopt0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; linarith
  · nlinarith [mul_pos hε h0, mul_le_mul_of_nonneg_left hopt1 hc.le]

theorem before_eq {n : ℕ} (p : Fin n → ℝ) (h : ℕ) (σ : Fin n → Fin 2) (i : Fin 2) (j : Fin n) :
    before p h σ i j = ∑ k, if σ k = i ∧ k ≠ j ∧ prec p h i k j then p k else 0 := by
  unfold before
  rw [sum_filter]

/-- Case `1 ≤ v < √2`: four jobs `b, b, 1 - b, v - b` (scaled by `s₁`), `b = v (v+1)/(v+2)`. -/
theorem lower_case1 (s₁ v : ℝ) (h₁ : 0 < s₁) (hv1 : 1 ≤ v) (hv2 : v ^ 2 < 2) :
    LowerCmax ![s₁, v * s₁] 1 (2 * (v + 1) / (v + 2)) := by
  set b := v * (v + 1) / (v + 2) with hb
  have hv2pos : 0 < v + 2 := by linarith
  have hbpos : 0 < b := by positivity
  have h1b : 0 < 1 - b := by
    rw [hb, sub_pos, div_lt_one hv2pos]; nlinarith
  have hvb : v - b = v / (v + 2) := by rw [hb]; field_simp; ring
  have hvbpos : 0 < v - b := by rw [hvb]; positivity
  have hvb_lt : v - b < b := by
    rw [hvb, hb, div_lt_div_iff_of_pos_right hv2pos]; nlinarith
  have h1b_le : 1 - b ≤ v - b := by linarith
  have h1b_lt : 1 - b < b := by linarith
  have hR : 1 + v - b = 2 * (v + 1) / (v + 2) := by rw [hb]; field_simp; ring
  have hRb : 2 * b / v = 1 + v - b := by
    rw [hR, hb]; field_simp
  have hvpos : 0 < v := by linarith
  -- job values
  set p : Fin 4 → ℝ := ![s₁ * b, s₁ * b, s₁ * (1 - b), s₁ * (v - b)] with hp
  have e0 : p 0 = s₁ * b := rfl
  have e1 : p 1 = s₁ * b := rfl
  have e2 : p 2 = s₁ * (1 - b) := rfl
  have e3 : p 3 = s₁ * (v - b) := rfl
  have l20 : p 2 < p 0 := by rw [e2, e0]; exact mul_lt_mul_of_pos_left h1b_lt h₁
  have l30 : p 3 < p 0 := by rw [e3, e0]; exact mul_lt_mul_of_pos_left hvb_lt h₁
  have l21 : p 2 < p 1 := by rw [e2, e1]; exact mul_lt_mul_of_pos_left h1b_lt h₁
  have l31 : p 3 < p 1 := by rw [e3, e1]; exact mul_lt_mul_of_pos_left hvb_lt h₁
  have l23 : p 2 ≤ p 3 := by rw [e2, e3]; exact mul_le_mul_of_nonneg_left h1b_le h₁.le
  have e01 : p 0 = p 1 := rfl
  set σ : Fin 4 → Fin 2 := ![1, 0, 0, 0] with hσ
  have hpos : ∀ j, 0 < p j := by
    intro j; fin_cases j
    · exact mul_pos h₁ hbpos
    · exact mul_pos h₁ hbpos
    · exact mul_pos h₁ h1b
    · exact mul_pos h₁ hvbpos
  have h23 : p 2 < p 3 ∨ p 2 = p 3 := l23.lt_or_eq
  have n02 : ¬ p 0 < p 2 := not_lt.2 l20.le
  have n03 : ¬ p 0 < p 3 := not_lt.2 l30.le
  have n12 : ¬ p 1 < p 2 := not_lt.2 l21.le
  have n13 : ¬ p 1 < p 3 := not_lt.2 l31.le
  have n32 : ¬ p 3 < p 2 := not_lt.2 l23
  have ne12 : ¬ p 1 = p 2 := l21.ne'
  have ne13 : ¬ p 1 = p 3 := l31.ne'
  have K1 : v * (1 + v - b) = 2 * b := by
    rw [← hRb]; field_simp
  have K3 : v * (1 - b) ≤ 1 := by
    rw [hb]
    rw [show v * (1 - v * (v + 1) / (v + 2)) = (v * (v + 2) - v * (v * (v + 1))) / (v + 2) by
      field_simp]
    rw [div_le_one hv2pos]
    nlinarith [mul_pos hvpos hvpos]
  have K4 : v ≤ 2 * b := by linarith
  have hss : 0 < s₁ * s₁ := mul_pos h₁ h₁
  have P1 : s₁ * s₁ * (v * (1 + v - b)) = s₁ * s₁ * (2 * b) := by rw [K1]
  have P3 : s₁ * s₁ * (v * (1 - b)) ≤ s₁ * s₁ * 1 := mul_le_mul_of_nonneg_left K3 hss.le
  have P4 : s₁ * s₁ * v ≤ s₁ * s₁ * (2 * b) := mul_le_mul_of_nonneg_left K4 hss.le
  have P5 : s₁ * s₁ * b ≤ s₁ * s₁ * (2 * b) := mul_le_mul_of_nonneg_left (by linarith) hss.le
  have P6 : s₁ * s₁ * v * v ≤ s₁ * s₁ * v * (2 * b) :=
    mul_le_mul_of_nonneg_left K4 (by positivity)
  have hNE : IsNE p ![s₁, v * s₁] 1 σ := by
    intro j i
    fin_cases j <;> fin_cases i <;>
      simp [Zhang2026SptLpt.compl, before_eq, Fin.sum_univ_four, σ, prec, l20, l30, l21, l31,
        h23, n02, n03, n12, n13, n32, e01, ne12, ne13] <;>
      rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
      simp only [e1, e2, e3] <;>
      linarith [P1, P3, P4, P5, P6]
  have hct : 2 * (v + 1) / (v + 2) ≤ Zhang2026SptLpt.compl p ![s₁, v * s₁] 1 σ 1 := by
    simp [Zhang2026SptLpt.compl, before_eq, Fin.sum_univ_four, σ, prec, l20, l30, l21, l31,
        h23, n02, n03, n12, n13, n32, e01, ne12, ne13]
    rw [e1, e2, e3, ← hR]
    apply le_of_eq
    field_simp
    ring
  have hload : ∀ i, ∑ k ∈ univ.filter (fun k => (![1, 0, 0, 1] : Fin 4 → Fin 2) k = i), p k ≤
      (![s₁, v * s₁] : Fin 2 → ℝ) i := by
    intro i
    rw [sum_filter, Fin.sum_univ_four]
    fin_cases i <;> simp [e1, e2, e3, e0] <;> nlinarith
  have hs : ∀ i, 0 < (![s₁, v * s₁] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact h₁
    · exact mul_pos hvpos h₁
  exact lower_of_instance _ hs _ (by positivity) p hpos σ hNE 1 hct _ hload

/-- Case `v ≥ √2`: three jobs `v - a, 1, a` (scaled by `s₁`), `a = 1/(v+1)`. -/
theorem lower_case2 (s₁ v : ℝ) (h₁ : 0 < s₁) (hv1 : 1 ≤ v) (hv2 : 2 ≤ v ^ 2) :
    LowerCmax ![s₁, v * s₁] 1 ((v + 2) / (v + 1)) := by
  set a := 1 / (v + 1) with ha
  have hvpos : 0 < v := by linarith
  have hv1pos : 0 < v + 1 := by linarith
  have hapos : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one hv1pos]; linarith
  have hb1 : 1 ≤ v - a := by
    rw [ha, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hv1pos]; nlinarith
  have hab : a < v - a := by linarith
  have hR : 1 + a = (v + 2) / (v + 1) := by rw [ha]; field_simp; ring
  have K2 : v * (1 + a) = 1 + (v - a) := by rw [ha]; field_simp; ring
  set p : Fin 3 → ℝ := ![s₁ * (v - a), s₁ * 1, s₁ * a] with hp
  have e0 : p 0 = s₁ * (v - a) := rfl
  have e1 : p 1 = s₁ * 1 := rfl
  have e2 : p 2 = s₁ * a := rfl
  have l20 : p 2 < p 0 := by rw [e2, e0]; exact mul_lt_mul_of_pos_left hab h₁
  have l21 : p 2 < p 1 := by rw [e2, e1]; exact mul_lt_mul_of_pos_left ha1 h₁
  have l10 : p 1 ≤ p 0 := by rw [e1, e0]; exact mul_le_mul_of_nonneg_left hb1 h₁.le
  have h10 : p 1 < p 0 ∨ p 1 = p 0 := l10.lt_or_eq
  have h10' : p 1 < p 0 ∨ p 0 = p 1 := h10.imp id Eq.symm
  have n02 : ¬ p 0 < p 2 := not_lt.2 l20.le
  have n12 : ¬ p 1 < p 2 := not_lt.2 l21.le
  have n01 : ¬ p 0 < p 1 := not_lt.2 l10
  have ne20 : ¬ p 2 = p 0 := l20.ne
  have ne21 : ¬ p 2 = p 1 := l21.ne
  have ne02 : ¬ p 0 = p 2 := l20.ne'
  have ne12 : ¬ p 1 = p 2 := l21.ne'
  set σ : Fin 3 → Fin 2 := ![1, 0, 0] with hσ
  have hpos : ∀ j, 0 < p j := by
    intro j; fin_cases j
    · exact mul_pos h₁ (by linarith)
    · exact mul_pos h₁ one_pos
    · exact mul_pos h₁ hapos
  have hss : 0 < s₁ * s₁ := mul_pos h₁ h₁
  have P2 : s₁ * s₁ * (v * (1 + a)) = s₁ * s₁ * (1 + (v - a)) := by rw [K2]
  have P3 : s₁ * s₁ * (v * a) ≤ s₁ * s₁ * (a + (v - a)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hss.le
  have P4 : s₁ * s₁ * (v - a) ≤ s₁ * s₁ * ((v - a) * v) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hss.le
  have hNE : IsNE p ![s₁, v * s₁] 1 σ := by
    intro j i
    fin_cases j <;> fin_cases i <;>
      simp [Zhang2026SptLpt.compl, before_eq, Fin.sum_univ_three, σ, prec, l20, l21, h10,
        n02, n12, n01, ne20, ne21, ne02, ne12, h10'] <;>
      (try split_ifs) <;>
      rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
      simp only [e0, e1, e2] <;>
      nlinarith [P2, P3, P4, hss, mul_pos hss hapos, mul_pos (mul_pos hss hvpos) hapos,
        mul_pos (mul_pos hss hvpos) hvpos]
  have hct : (v + 2) / (v + 1) ≤ Zhang2026SptLpt.compl p ![s₁, v * s₁] 1 σ 1 := by
    simp [Zhang2026SptLpt.compl, before_eq, Fin.sum_univ_three, σ, prec, l20, l21, h10,
        n02, n12, n01, ne20, ne21, ne02, ne12]
    rw [e1, e2, ← hR]
    apply le_of_eq
    field_simp
  have hload : ∀ i, ∑ k ∈ univ.filter (fun k => (![1, 0, 1] : Fin 3 → Fin 2) k = i), p k ≤
      (![s₁, v * s₁] : Fin 2 → ℝ) i := by
    intro i
    rw [sum_filter, Fin.sum_univ_three]
    fin_cases i <;> simp [e1, e2, e0] <;> nlinarith
  have hs : ∀ i, 0 < (![s₁, v * s₁] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact h₁
    · exact mul_pos hvpos h₁
  exact lower_of_instance _ hs _ (by positivity) p hpos σ hNE 1 hct _ hload

end ZSL26T2L

open ZSL26T2 ZSL26T2L in
theorem solution (s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₁₂ : s₁ ≤ s₂) :
    Zhang2026SptLpt.PoACmaxEq ![s₁, s₂] 1 (Zhang2026SptLpt.poaTwo (s₂ / s₁)) := by
  refine ⟨upper s₁ s₂ h₁ h₁₂, ?_⟩
  set v := s₂ / s₁ with hv
  have hvs : v * s₁ = s₂ := by rw [hv]; field_simp
  have hv1 : 1 ≤ v := by rw [hv, le_div_iff₀ h₁]; linarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [← hvs]
  unfold Zhang2026SptLpt.poaTwo
  split_ifs with h
  · rcases h.lt_or_eq with hlt | heq
    · exact lower_case1 s₁ v h₁ hv1 (by nlinarith)
    · have hv2 : v ^ 2 = 2 := by rw [heq, h2]
      have he : 2 * (v + 1) / (v + 2) = (v + 2) / (v + 1) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        nlinarith
      rw [he]
      exact lower_case2 s₁ v h₁ hv1 hv2.ge
  · push_neg at h
    exact lower_case2 s₁ v h₁ hv1 (by nlinarith)
