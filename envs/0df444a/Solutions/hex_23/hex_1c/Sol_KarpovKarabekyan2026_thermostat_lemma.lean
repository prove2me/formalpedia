-- Prove2me | solution 1 for KarpovKarabekyan2026.thermostat_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:16:26.115569+00:00
-- url     : https://prove2.me/submissions/2a09e961-8d59-491b-95dc-4652acd7c9e7

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKThermoAux

open KarpovKarabekyan2026

section snoc

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Bool)

lemma sumABelow_cs (k : Fin n) :
    sumABelow m c k.castSucc = sumABelow (Fin.init m) (Fin.init c) k := by
  unfold sumABelow
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have : ¬ (Fin.last n < k.castSucc) := not_lt.mpr (Fin.castSucc_lt_last k).le
  simp [this, Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma sumBAbove_cs (k : Fin n) :
    sumBAbove m c k.castSucc = sumBAbove (Fin.init m) (Fin.init c) k +
      (if c (Fin.last n) = false then m (Fin.last n) else 0) := by
  unfold sumBAbove
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last k, Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma sumABelow_last :
    sumABelow m c (Fin.last n) = sumA (Fin.init m) (Fin.init c) := by
  unfold sumABelow sumA
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last, Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma sumBAbove_last : sumBAbove m c (Fin.last n) = 0 := by
  unfold sumBAbove
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  have : ∀ i : Fin n, ¬ (Fin.last n < i.castSucc) := fun i =>
    not_lt.mpr (Fin.castSucc_lt_last i).le
  simp [this]

lemma sumA_snoc :
    sumA m c = sumA (Fin.init m) (Fin.init c) +
      (if c (Fin.last n) = true then m (Fin.last n) else 0) := by
  unfold sumA
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.init]
  all_goals (apply Finset.sum_congr rfl; intro x _; congr)

lemma sum_snoc : ∑ k, m k = ∑ k, Fin.init m k + m (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]; rfl

end snoc

lemma sumA_le {n : ℕ} (m : Fin n → ℕ) (c : Fin n → Bool) : sumA m c ≤ ∑ k, m k := by
  unfold sumA
  exact Finset.sum_le_sum_of_subset (filter_subset _ _)

lemma ext_snoc {n : ℕ} (c1 c2 : Fin (n + 1) → Bool) (h1 : Fin.init c1 = Fin.init c2)
    (h2 : c1 (Fin.last n) = c2 (Fin.last n)) : c1 = c2 := by
  funext i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast k => exact congrFun h1 k

section step

variable {n : ℕ} (m : Fin (n + 1) → ℕ)

/-- An `A`-last colouring is a configuration iff its restriction is one with `α ≤ e`. -/
lemma cfg_A (e : ℕ) (c : Fin (n + 1) → Bool) (hl : c (Fin.last n) = true) :
    IsConfiguration m e c ↔
      IsConfiguration (Fin.init m) e (Fin.init c) ∧ sumA (Fin.init m) (Fin.init c) ≤ e := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have := h k.castSucc
      rw [sumABelow_cs, sumBAbove_cs, hl] at this
      simpa [Fin.init] using this
    · have := (h (Fin.last n)).1 hl
      rw [sumABelow_last, sumBAbove_last] at this
      omega
  · rintro ⟨h, hα⟩ k
    induction k using Fin.lastCases with
    | last =>
      rw [sumABelow_last, sumBAbove_last]
      refine ⟨fun _ => by omega, fun hb => by rw [hl] at hb; exact absurd hb (by decide)⟩
    | cast k =>
      rw [sumABelow_cs, sumBAbove_cs, hl]
      simpa [Fin.init] using h k

/-- A `B`-last colouring with `d ≤ e` is a configuration for `e` iff its restriction is one
for `e - d` with `α > e - d`. -/
lemma cfg_B (e : ℕ) (c : Fin (n + 1) → Bool) (hl : c (Fin.last n) = false)
    (hd : m (Fin.last n) ≤ e) :
    IsConfiguration m e c ↔
      IsConfiguration (Fin.init m) (e - m (Fin.last n)) (Fin.init c) ∧
        e - m (Fin.last n) < sumA (Fin.init m) (Fin.init c) := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have := h k.castSucc
      rw [sumABelow_cs, sumBAbove_cs, hl] at this
      simp only [if_true] at this
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have := this.1 h1; omega
      · have := this.2 h1; simp only [Fin.init] at this ⊢; omega
    · have := (h (Fin.last n)).2 hl
      rw [sumABelow_last, sumBAbove_last] at this
      omega
  · rintro ⟨h, hα⟩ k
    induction k using Fin.lastCases with
    | last =>
      rw [sumABelow_last, sumBAbove_last]
      refine ⟨fun ha => by rw [hl] at ha; exact absurd ha (by decide), fun _ => by omega⟩
    | cast k =>
      rw [sumABelow_cs, sumBAbove_cs, hl]
      simp only [if_true]
      have := h k
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have := this.1 h1; omega
      · have := this.2 h1; simp only [Fin.init] at this ⊢; omega

/-- A `B`-last colouring with `e < d` is a configuration for `e` iff it is all `B`. -/
lemma cfg_B_small (e : ℕ) (c : Fin (n + 1) → Bool) (hl : c (Fin.last n) = false)
    (hd : e < m (Fin.last n)) :
    IsConfiguration m e c ↔ ∀ k, Fin.init c k = false := by
  constructor
  · intro h k
    have := h k.castSucc
    rw [sumABelow_cs, sumBAbove_cs, hl] at this
    simp only [if_true] at this
    by_contra hk
    have := this.1 (by simpa [Fin.init] using hk)
    omega
  · intro h k
    induction k using Fin.lastCases with
    | last =>
      rw [sumABelow_last, sumBAbove_last]
      refine ⟨fun ha => by rw [hl] at ha; exact absurd ha (by decide), fun _ => by omega⟩
    | cast k =>
      rw [sumABelow_cs, sumBAbove_cs, hl]
      simp only [if_true]
      refine ⟨fun h1 => ?_, fun _ => by omega⟩
      have := h k
      simp only [Fin.init] at this
      rw [this] at h1; exact absurd h1 (by decide)

lemma sumA_allB {k : ℕ} (m' : Fin k → ℕ) (c : Fin k → Bool) (h : ∀ i, c i = false) :
    sumA m' c = 0 := by
  unfold sumA
  apply Finset.sum_eq_zero
  intro i hi
  simp [h i] at hi

variable (hpos : ∀ k, 0 < m k)
  (ha : ∀ e, e < ∑ k, Fin.init m k →
    ∃! c, IsConfiguration (Fin.init m) e c ∧ e < sumA (Fin.init m) c)
  (hb : ∀ e, ∃! c, IsConfiguration (Fin.init m) e c ∧ sumA (Fin.init m) c ≤ e)

include hb in
lemma ex_A (e : ℕ) : ∃ c, IsConfiguration m e c ∧ c (Fin.last n) = true := by
  obtain ⟨c', hc', -⟩ := hb e
  refine ⟨Fin.snoc c' true, ?_, by simp⟩
  rw [cfg_A m e _ (by simp)]
  simpa [Fin.init_snoc] using hc'

include ha in
lemma ex_B (e : ℕ) (he : e < ∑ k, m k) :
    ∃ c, IsConfiguration m e c ∧ c (Fin.last n) = false := by
  by_cases hd : m (Fin.last n) ≤ e
  · rw [sum_snoc] at he
    obtain ⟨c', hc', -⟩ := ha (e - m (Fin.last n)) (by omega)
    refine ⟨Fin.snoc c' false, ?_, by simp⟩
    rw [cfg_B m e _ (by simp) hd]
    simpa [Fin.init_snoc] using hc'
  · refine ⟨fun _ => false, ?_, rfl⟩
    rw [cfg_B_small m e _ rfl (by omega)]
    intro k; rfl

include ha hb in
lemma uniq (e : ℕ) (c1 c2 : Fin (n + 1) → Bool) (h1 : IsConfiguration m e c1)
    (h2 : IsConfiguration m e c2) (hl : c1 (Fin.last n) = c2 (Fin.last n)) : c1 = c2 := by
  apply ext_snoc _ _ _ hl
  cases hc : c1 (Fin.last n)
  · have hc2 : c2 (Fin.last n) = false := hl ▸ hc
    by_cases hd : m (Fin.last n) ≤ e
    · rw [cfg_B m e _ hc hd] at h1
      rw [cfg_B m e _ hc2 hd] at h2
      have hlt : e - m (Fin.last n) < ∑ k, Fin.init m k :=
        lt_of_lt_of_le h1.2 (sumA_le _ _)
      exact (ha _ hlt).unique h1 h2
    · rw [cfg_B_small m e _ hc (by omega)] at h1
      rw [cfg_B_small m e _ hc2 (by omega)] at h2
      funext k; rw [h1 k, h2 k]
  · have hc2 : c2 (Fin.last n) = true := hl ▸ hc
    rw [cfg_A m e _ hc] at h1
    rw [cfg_A m e _ hc2] at h2
    exact (hb e).unique h1 h2

end step

/-- The three claims (a), (b), (c) of the paper's induction. -/
def Claims (n : ℕ) : Prop :=
  ∀ m : Fin n → ℕ, (∀ k, 0 < m k) →
    (∀ e, e < ∑ k, m k → ∃! c, IsConfiguration m e c ∧ e < sumA m c) ∧
    (∀ e, ∃! c, IsConfiguration m e c ∧ sumA m c ≤ e) ∧
    (∀ e1 e2 c1 c2, IsConfiguration m e1 c1 → e1 < sumA m c1 →
      IsConfiguration m e2 c2 → sumA m c2 ≤ e2 → (sumA m c1 ≤ e2 ↔ e1 < sumA m c2))

lemma claims_zero : Claims 0 := by
  intro m _
  have hs : ∀ c : Fin 0 → Bool, sumA m c = 0 := fun c => by simp [sumA]
  have hcfg : ∀ e (c : Fin 0 → Bool), IsConfiguration m e c := fun e c k => k.elim0
  refine ⟨fun e he => by simp at he, fun e => ?_, fun e1 e2 c1 c2 _ h1 => by
    rw [hs] at h1; omega⟩
  refine ⟨Fin.elim0, ⟨hcfg e _, by rw [hs]; omega⟩, fun c _ => funext fun k => k.elim0⟩

lemma claims_succ (n : ℕ) (ih : Claims n) : Claims (n + 1) := by
  intro m hpos
  obtain ⟨ha, hb, hc⟩ := ih (Fin.init m) (fun k => hpos _)
  set d := m (Fin.last n) with hd
  set M' := ∑ k, Fin.init m k with hM'
  have hM : ∑ k, m k = M' + d := sum_snoc m
  have hdpos : 0 < d := hpos _
  -- value of `α` on configurations, by last colour
  -- `A`-last: `α = α' + d` with `α' ≤ e`; `B`-last: `α = α'`
  have valA : ∀ e c, IsConfiguration m e c → c (Fin.last n) = true →
      IsConfiguration (Fin.init m) e (Fin.init c) ∧ sumA (Fin.init m) (Fin.init c) ≤ e ∧
        sumA m c = sumA (Fin.init m) (Fin.init c) + d := by
    intro e c h hl
    have := (cfg_A m e c hl).mp h
    exact ⟨this.1, this.2, by rw [sumA_snoc, hl]; simp [hd]⟩
  have valB : ∀ e c, IsConfiguration m e c → c (Fin.last n) = false →
      sumA m c = sumA (Fin.init m) (Fin.init c) ∧
      ((d ≤ e ∧ IsConfiguration (Fin.init m) (e - d) (Fin.init c) ∧
        e - d < sumA (Fin.init m) (Fin.init c)) ∨ (e < d ∧ sumA m c = 0)) := by
    intro e c h hl
    have hs : sumA m c = sumA (Fin.init m) (Fin.init c) := by rw [sumA_snoc, hl]; simp
    refine ⟨hs, ?_⟩
    by_cases hde : d ≤ e
    · exact Or.inl ⟨hde, (cfg_B m e c hl hde).mp h⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hs]; exact sumA_allB _ _ ((cfg_B_small m e c hl (by omega)).mp h)
  have hle' : ∀ c', sumA (Fin.init m) c' ≤ M' := fun c' => sumA_le _ _
  -- (2): for a `B`-last configuration at `e1` and an `A`-last one at `e2`
  have key : ∀ e1 e2 c1 c2, IsConfiguration m e1 c1 → c1 (Fin.last n) = false →
      IsConfiguration m e2 c2 → c2 (Fin.last n) = true →
      (sumA m c1 ≤ e2 ↔ e1 < sumA m c2) := by
    intro e1 e2 c1 c2 h1 l1 h2 l2
    obtain ⟨s1, hB⟩ := valB e1 c1 h1 l1
    obtain ⟨g2, a2, s2⟩ := valA e2 c2 h2 l2
    rcases hB with ⟨hde, g1, a1⟩ | ⟨hde, z1⟩
    · have := hc (e1 - d) e2 (Fin.init c1) (Fin.init c2) g1 a1 g2 a2
      rw [s1, s2]; omega
    · rw [z1, s2]; omega
  -- every configuration's `α` and last colour
  have exA := ex_A m hb
  have exB := ex_B m ha
  have un := uniq m ha hb
  have hαle : ∀ c, sumA m c ≤ M' + d := fun c => hM ▸ sumA_le _ _
  refine ⟨fun e he => ?_, fun e => ?_, fun e1 e2 c1 c2 h1 a1 h2 a2 => ?_⟩
  · -- (a)
    obtain ⟨cA, hA, lA⟩ := exA e
    obtain ⟨cB, hB', lB⟩ := exB e he
    have k := key e e cB cA hB' lB hA lA
    by_cases hΛ : e < sumA m cA
    · refine ⟨cA, ⟨hA, hΛ⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
      cases hcl : c (Fin.last n)
      · exfalso
        have := key e e c cA hc1 hcl hA lA; omega
      · exact un e c cA hc1 hA (by rw [hcl, lA])
    · have hU : e < sumA m cB := by omega
      refine ⟨cB, ⟨hB', hU⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
      cases hcl : c (Fin.last n)
      · exact un e c cB hc1 hB' (by rw [hcl, lB])
      · exfalso
        have := key e e cB c hB' lB hc1 hcl; omega
  · -- (b)
    obtain ⟨cA, hA, lA⟩ := exA e
    by_cases hΛ : sumA m cA ≤ e
    · refine ⟨cA, ⟨hA, hΛ⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
      cases hcl : c (Fin.last n)
      · exfalso
        have := key e e c cA hc1 hcl hA lA; omega
      · exact un e c cA hc1 hA (by rw [hcl, lA])
    · have he : e < ∑ k, m k := by have := hαle cA; omega
      obtain ⟨cB, hB', lB⟩ := exB e he
      have k := key e e cB cA hB' lB hA lA
      refine ⟨cB, ⟨hB', by omega⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
      cases hcl : c (Fin.last n)
      · exact un e c cB hc1 hB' (by rw [hcl, lB])
      · exfalso; exact hΛ (by rw [un e c cA hc1 hA (by rw [hcl, lA])] at hc2; exact hc2)
  · -- (c)
    have he1 : e1 < ∑ k, m k := lt_of_lt_of_le a1 (sumA_le _ _)
    obtain ⟨A1, hA1, lA1⟩ := exA e1
    obtain ⟨B1, hB1, lB1⟩ := exB e1 he1
    obtain ⟨A2, hA2, lA2⟩ := exA e2
    have P1 := key e1 e2 B1 A2 hB1 lB1 hA2 lA2
    have K1 := key e1 e1 B1 A1 hB1 lB1 hA1 lA1
    -- identify c1
    have c1v : sumA m c1 = sumA m A1 ∨ sumA m c1 = sumA m B1 := by
      cases hcl : c1 (Fin.last n)
      · exact Or.inr (by rw [un e1 c1 B1 h1 hB1 (by rw [hcl, lB1])])
      · exact Or.inl (by rw [un e1 c1 A1 h1 hA1 (by rw [hcl, lA1])])
    by_cases he2 : e2 < ∑ k, m k
    · obtain ⟨B2, hB2, lB2⟩ := exB e2 he2
      have P2 := key e2 e1 B2 A1 hB2 lB2 hA1 lA1
      have K2 := key e2 e2 B2 A2 hB2 lB2 hA2 lA2
      have c2v : sumA m c2 = sumA m A2 ∨ sumA m c2 = sumA m B2 := by
        cases hcl : c2 (Fin.last n)
        · exact Or.inr (by rw [un e2 c2 B2 h2 hB2 (by rw [hcl, lB2])])
        · exact Or.inl (by rw [un e2 c2 A2 h2 hA2 (by rw [hcl, lA2])])
      rcases c1v with v1 | v1 <;> rcases c2v with v2 | v2 <;> rw [v1, v2] <;>
        rw [v1] at a1 <;> rw [v2] at a2 <;> omega
    · -- `c2` is `A`-last
      have c2A : c2 = A2 := by
        cases hcl : c2 (Fin.last n)
        · exfalso
          obtain ⟨s, hB⟩ := valB e2 c2 h2 hcl
          rcases hB with ⟨hde, -, a⟩ | ⟨hde, -⟩
          · have := hle' (Fin.init c2); omega
          · omega
        · exact un e2 c2 A2 h2 hA2 (by rw [hcl, lA2])
      subst c2A
      have hB1le : sumA m B1 ≤ M' := by
        obtain ⟨s, -⟩ := valB e1 B1 hB1 lB1; rw [s]; exact hle' _
      have := hαle c1
      constructor
      · intro _; exact P1.mp (by omega)
      · intro _; omega

lemma claims_all (n : ℕ) : Claims n := by
  induction n with
  | zero => exact claims_zero
  | succ n ih => exact claims_succ n ih

end KKThermoAux

open KarpovKarabekyan2026 KKThermoAux in
theorem solution (ℓ : ℕ) (m : Fin (ℓ + 1) → ℕ) (hpos : ∀ k, 0 < m k) (e : ℕ)
    (he : e < ∑ k, m k) (γ : Bool) :
    ∃! c : Fin (ℓ + 1) → Bool, IsConfiguration m e c ∧ c (Fin.last ℓ) = γ := by
  obtain ⟨ha, hb, -⟩ := claims_all ℓ (Fin.init m) (fun k => hpos _)
  cases γ
  · obtain ⟨c, hc, hl⟩ := ex_B m ha e he
    exact ⟨c, ⟨hc, hl⟩, fun c' ⟨h1, h2⟩ => uniq m ha hb e c' c h1 hc (by rw [h2, hl])⟩
  · obtain ⟨c, hc, hl⟩ := ex_A m hb e
    exact ⟨c, ⟨hc, hl⟩, fun c' ⟨h1, h2⟩ => uniq m ha hb e c' c h1 hc (by rw [h2, hl])⟩
