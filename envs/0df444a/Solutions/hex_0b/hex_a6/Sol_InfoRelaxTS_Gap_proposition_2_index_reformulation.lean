-- Prove2me | solution 1 for InfoRelaxTS.Gap.proposition_2_index_reformulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:56:19.254767+00:00
-- url     : https://prove2.me/submissions/ae667540-69a1-4d1f-b4b3-4a64bea0da3a

import Mathlib

namespace InfoRelaxTS.Gap

/-- Number of pulls strictly before time `t` (0-based) for the pull-time set `S`. -/
def pcnt (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter (· < t)).card

theorem pcnt_zero (S : Finset ℕ) : pcnt S 0 = 0 := by simp [pcnt]

theorem pcnt_succ (S : Finset ℕ) (t : ℕ) :
    pcnt S (t + 1) = pcnt S t + if t ∈ S then 1 else 0 := by
  unfold pcnt
  have : S.filter (· < t + 1) = S.filter (· < t) ∪ S.filter (· = t) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, h⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨h1, by omega⟩, ⟨h1, by omega⟩]
  rw [this, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]; exact ⟨t, by ext s; simp; intro hs; subst hs; exact h⟩
    · rw [Finset.card_eq_zero]; ext s; simp; intro hs hst; subst hst; exact h hs
  · rw [Finset.disjoint_filter]; intro s _ h1 h2; omega

theorem pcnt_le (S : Finset ℕ) (t : ℕ) : pcnt S t ≤ t := by
  induction t with
  | zero => simp [pcnt_zero]
  | succ t ih => rw [pcnt_succ]; split_ifs <;> omega

theorem pcnt_mono (S : Finset ℕ) {t u : ℕ} (h : t ≤ u) : pcnt S t ≤ pcnt S u := by
  induction u with
  | zero => have : t = 0 := by omega
            subst this; exact le_rfl
  | succ u ih =>
    rcases Nat.lt_or_ge t (u + 1) with h' | h'
    · rw [pcnt_succ]; have := ih (by omega); split_ifs <;> omega
    · have : t = u + 1 := by omega
      subst this; exact le_rfl

/-- Abel summation for the penalty telescoping. -/
theorem abel_pen (G : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((T : ℝ) - (t + 1)) * (G (t + 1) - G t) =
      ∑ t ∈ Finset.range T, G t - T * G 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : ∑ t ∈ Finset.range T, (((T + 1 : ℕ) : ℝ) - (t + 1)) * (G (t + 1) - G t) =
        ∑ t ∈ Finset.range T, ((T : ℝ) - (t + 1)) * (G (t + 1) - G t) +
        ∑ t ∈ Finset.range T, (G (t + 1) - G t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [e, ih, Finset.sum_range_sub]
    push_cast; ring

/-- The values used at pull times enumerate `0, …, m - 1`. -/
theorem sum_pulls (S : Finset ℕ) (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (if t ∈ S then f (pcnt S t) else 0) =
      ∑ i ∈ Finset.range (pcnt S T), f i := by
  induction T with
  | zero => simp [pcnt_zero]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, pcnt_succ]
    split_ifs
    · rw [Finset.sum_range_succ]
    · simp

theorem count_nonpulls (S : Finset ℕ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (if t ∈ S then (0 : ℝ) else 1) = T - pcnt S T := by
  induction T with
  | zero => simp [pcnt_zero]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, pcnt_succ]
    split_ifs <;> push_cast <;> ring

/-- Inner objective (46) of the single-armed IRS.V-EMax problem, for pull-time set `S`. -/
noncomputable def idxObj (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ((if t ∈ S then μh (pcnt S t) else lam) -
    ((T : ℝ) - (t + 1)) * (Γ (pcnt S (t + 1)) - Γ (pcnt S t)))

/-- Closed form (49). -/
noncomputable def idxVal (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) (m : ℕ) : ℝ :=
  T * Γ 0 + ((T : ℝ) - m) * (lam - (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one Γ) +
    ∑ i ∈ Finset.range m, (μh i - Γ i)

theorem idxObj_eq (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) (S : Finset ℕ) :
    idxObj T μh Γ lam S = ∑ i ∈ Finset.range (pcnt S T), μh i + ((T : ℝ) - pcnt S T) * lam +
      T * Γ 0 - ∑ t ∈ Finset.range T, Γ (pcnt S t) := by
  unfold idxObj
  rw [Finset.sum_sub_distrib, abel_pen (fun t => Γ (pcnt S t)) T, pcnt_zero]
  have h1 : ∑ t ∈ Finset.range T, (if t ∈ S then μh (pcnt S t) else lam) =
      ∑ t ∈ Finset.range T, (if t ∈ S then μh (pcnt S t) else 0) +
      lam * ∑ t ∈ Finset.range T, (if t ∈ S then (0 : ℝ) else 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [h1, sum_pulls, count_nonpulls]
  ring

theorem sum_Gamma_split (S : Finset ℕ) (Γ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, Γ (pcnt S t) = ∑ i ∈ Finset.range (pcnt S T), Γ i +
      ∑ t ∈ Finset.range T, (if t ∈ S then 0 else Γ (pcnt S t)) := by
  rw [← sum_pulls S Γ T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

theorem idxObj_le (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) (S : Finset ℕ) :
    idxObj T μh Γ lam S ≤ idxVal T μh Γ lam (pcnt S T) := by
  set m := pcnt S T with hm
  set g := (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one Γ with hg
  have hlow : ∑ t ∈ Finset.range T, (if t ∈ S then 0 else Γ (pcnt S t)) ≥ ((T : ℝ) - m) * g := by
    have : ∀ t ∈ Finset.range T, (if t ∈ S then (0 : ℝ) else 1) * g ≤
        (if t ∈ S then 0 else Γ (pcnt S t)) := by
      intro t ht
      split_ifs
      · simp
      · rw [one_mul]
        refine Finset.inf'_le _ ?_
        have := pcnt_mono S (le_of_lt (Finset.mem_range.mp ht))
        simp only [Finset.mem_range]; omega
    have h2 := Finset.sum_le_sum this
    rw [← Finset.sum_mul, count_nonpulls] at h2
    linarith
  rw [idxObj_eq, sum_Gamma_split]
  unfold idxVal
  rw [← hm, ← hg, Finset.sum_sub_distrib]
  linarith

/-- The pull-time set realizing (49) at total pulls `m` and minimizer `k ≤ m`. -/
def idxSet (T m k : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun t => t < k ∨ T - m + k ≤ t)

theorem pcnt_idxSet (T m k : ℕ) (hm : m ≤ T) (hk : k ≤ m) (t : ℕ) (ht : t ≤ T) :
    pcnt (idxSet T m k) t = if t ≤ k then t else if t ≤ T - m + k then k else t - (T - m) := by
  induction t with
  | zero => simp [pcnt_zero]
  | succ t ih =>
    rw [pcnt_succ, ih (by omega)]
    have hmem : t ∈ idxSet T m k ↔ t < k ∨ T - m + k ≤ t := by
      simp only [idxSet, Finset.mem_filter, Finset.mem_range]; omega
    by_cases h1 : t < k
    · have : t ∈ idxSet T m k := hmem.mpr (Or.inl h1)
      simp only [this, if_true]; split_ifs <;> omega
    · by_cases h2 : T - m + k ≤ t
      · have : t ∈ idxSet T m k := hmem.mpr (Or.inr h2)
        simp only [this, if_true]; split_ifs <;> omega
      · have : t ∉ idxSet T m k := fun h => by rcases hmem.mp h with h | h <;> omega
        simp only [this, if_false]; split_ifs <;> omega

theorem idxObj_attain (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) (m : ℕ) (hm : m ≤ T) :
    ∃ S : Finset ℕ, idxObj T μh Γ lam S = idxVal T μh Γ lam m := by
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one Γ (s := Finset.range (m + 1))
  have hkm : k ≤ m := by simp at hk; omega
  refine ⟨idxSet T m k, ?_⟩
  have hcT : pcnt (idxSet T m k) T = m := by
    rw [pcnt_idxSet T m k hm hkm T le_rfl]; split_ifs <;> omega
  rw [idxObj_eq, sum_Gamma_split, hcT]
  have hrest : ∑ t ∈ Finset.range T, (if t ∈ idxSet T m k then 0 else Γ (pcnt (idxSet T m k) t)) =
      ((T : ℝ) - m) * Γ k := by
    have : ∀ t ∈ Finset.range T, (if t ∈ idxSet T m k then 0 else Γ (pcnt (idxSet T m k) t)) =
        (if t ∈ idxSet T m k then (0 : ℝ) else 1) * Γ k := by
      intro t ht
      split_ifs with h
      · simp
      · rw [one_mul]
        have hmem : ¬ (t < k ∨ T - m + k ≤ t) := by
          intro h'; apply h; simp only [idxSet, Finset.mem_filter, Finset.mem_range]
          exact ⟨Finset.mem_range.mp ht, h'⟩
        rw [pcnt_idxSet T m k hm hkm t (by simp at ht; omega)]
        split_ifs <;> first | rfl | (congr 1; omega) | omega
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, count_nonpulls, hcT]
  rw [hrest]
  unfold idxVal
  rw [← hkmin, Finset.sum_sub_distrib]
  ring

/-- Proposition 2: the inner problem (46) equals the closed form (49). -/
theorem prop2 (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) :
    ((Finset.range T).powerset).sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun S => idxObj T μh Γ lam S) =
      (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun m => idxVal T μh Γ lam m) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun S hS => ?_
    refine (idxObj_le T μh Γ lam S).trans (Finset.le_sup' (fun m => idxVal T μh Γ lam m) ?_)
    simp only [Finset.mem_range]
    have := pcnt_le S T; omega
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hmT : m ≤ T := by simp at hm; omega
    obtain ⟨S, hS⟩ := idxObj_attain T μh Γ lam m hmT
    -- `S` may contain times ≥ T only through `idxSet`, which is a subset of `range T`
    have hsub : ∃ S' ∈ (Finset.range T).powerset, idxObj T μh Γ lam S' = idxVal T μh Γ lam m := by
      refine ⟨S ∩ Finset.range T, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
      rw [← hS]
      unfold idxObj
      have hp : ∀ t, t ≤ T → pcnt (S ∩ Finset.range T) t = pcnt S t := by
        intro t ht; unfold pcnt; congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      refine Finset.sum_congr rfl fun t ht => ?_
      have htT : t < T := Finset.mem_range.mp ht
      rw [hp t htT.le, hp (t + 1) htT]
      have hmem : (t ∈ S ∩ Finset.range T) ↔ t ∈ S := by simp [htT]
      rw [if_congr hmem rfl rfl]
    obtain ⟨S', hS', hval⟩ := hsub
    rw [← hval]
    exact Finset.le_sup' (fun S => idxObj T μh Γ lam S) hS'

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap in
theorem solution (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) :
    ((Finset.range T).powerset).sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun S =>
      ∑ t ∈ Finset.range T,
        ((if t ∈ S then μh ((S.filter (· < t)).card) else lam) -
          ((T : ℝ) - (t + 1)) * (Γ ((S.filter (· < t + 1)).card) - Γ ((S.filter (· < t)).card)))) =
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun m =>
      T * Γ 0 + ((T : ℝ) - m) * (lam - (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one Γ) +
        ∑ i ∈ Finset.range m, (μh i - Γ i)) :=
  InfoRelaxTS.Gap.prop2 T μh Γ lam
