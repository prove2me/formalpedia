-- Prove2me | solution 1 for BBMS2026.ordered_paths
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:37:51.810089+00:00
-- url     : https://prove2.me/submissions/675b2fc4-8209-4da8-9946-c131b8b78046

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace BBMS2026

open Finset

theorem P_le_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M) : P n d ≤ M := by
  apply csSup_le
  · exact ⟨0, ∅, fun σ hσ => by simp at hσ, rfl⟩
  · rintro k ⟨A, hA, rfl⟩
    exact hM A hA

theorem le_P_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M)
    (A : Finset (Equiv.Perm (Fin n))) (hA : IsChebArray d A) : A.card ≤ P n d := by
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro k ⟨B, hB, rfl⟩
    exact hM B hB
  · exact ⟨A, hA, rfl⟩

theorem P_eq_of {n d M : ℕ}
    (hM : ∀ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A → A.card ≤ M)
    (A : Finset (Equiv.Perm (Fin n))) (hA : IsChebArray d A) (hcard : A.card = M) :
    P n d = M :=
  le_antisymm (P_le_of hM) (hcard ▸ le_P_of hM A hA)

theorem exists_far {n d : ℕ} (hd : 0 < d) (σ τ : Equiv.Perm (Fin n))
    (h : d ≤ chebDist σ τ) : ∃ x, d ≤ Nat.dist (σ x : ℕ) (τ x : ℕ) := by
  unfold chebDist at h
  obtain ⟨x, -, hx⟩ := (Finset.le_sup_iff (by simpa using hd)).1 h
  exact ⟨x, hx⟩

theorem card_filter_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x => p (σ x)).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨σ.symm y, by simpa using hy, by simp⟩

theorem card_top_half (d : ℕ) :
    (Finset.univ.filter fun y : Fin (2 * d) => d ≤ (y : ℕ)).card = d := by
  have h : (Finset.univ.filter fun y : Fin (2 * d) => d ≤ (y : ℕ)).map Fin.valEmbedding
      = Finset.Ico d (2 * d) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]
  omega

theorem array_card_le_choose (d : ℕ) (A : Finset (Equiv.Perm (Fin (2 * d))))
    (hA : IsChebArray d A) : A.card ≤ (2 * d).choose d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : A.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ =>
      Equiv.ext fun x => absurd x.isLt (by simp)
    simpa using this
  let H : Equiv.Perm (Fin (2 * d)) → Finset (Fin (2 * d)) :=
    fun σ => Finset.univ.filter fun x => d ≤ (σ x : ℕ)
  have hmaps : ∀ σ ∈ A, H σ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (2 * d))) := by
    intro σ _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simp only [H]
    rw [card_filter_perm σ (fun y : Fin (2 * d) => d ≤ (y : ℕ)), card_top_half]
  have hinj : Set.InjOn H A := by
    intro σ hσ τ hτ hHst
    by_contra hne
    obtain ⟨x, hx⟩ := exists_far hd σ τ (hA σ hσ τ hτ hne)
    have hmem : x ∈ H σ ↔ x ∈ H τ := by rw [hHst]
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 := (σ x).isLt
    have h2 := (τ x).isLt
    unfold Nat.dist at hx
    by_cases hs : d ≤ (σ x : ℕ)
    · have ht := hmem.1 hs
      omega
    · have ht : ¬ d ≤ (τ x : ℕ) := fun h => hs (hmem.2 h)
      omega
  have := Finset.card_le_card_of_injOn H hmaps hinj
  simpa [Finset.card_powersetCard] using this

theorem diagonal_upper_bound (d : ℕ) : P (2 * d) d ≤ (2 * d).choose d :=
  P_le_of (array_card_le_choose d)

theorem P_self (d : ℕ) : P d d = 1 := by
  have hM : ∀ A : Finset (Equiv.Perm (Fin d)), IsChebArray d A → A.card ≤ 1 := by
    intro A hA
    refine Finset.card_le_one.2 fun σ hσ τ hτ => ?_
    by_contra hne
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact hne (Subsingleton.elim σ τ)
    obtain ⟨x, hx⟩ := exists_far hd σ τ (hA σ hσ τ hτ hne)
    have h1 := (σ x).isLt
    have h2 := (τ x).isLt
    unfold Nat.dist at hx
    omega
  refine P_eq_of hM {1} ?_ (by simp)
  intro σ hσ τ hτ hne
  simp only [Finset.mem_singleton] at hσ hτ
  exact absurd (hσ.trans hτ.symm) hne
/-- A permutation from an explicit bijective table. -/
def pm {n : ℕ} (f g : Fin n → Fin n) (h₁ : Function.LeftInverse g f)
    (h₂ : Function.RightInverse g f) : Equiv.Perm (Fin n) :=
  ⟨f, g, h₁, h₂⟩

/-- The paper's array for `d = 1` (rows `σ_S - 1`). -/
def rowsOne : Finset (Equiv.Perm (Fin 2)) :=
  {pm ![1, 0] ![1, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 1] ![0, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

/-- The paper's array for `d = 2` (rows `σ_S - 1`). -/
def rowsTwo : Finset (Equiv.Perm (Fin 4)) :=
  {pm ![2, 3, 1, 0] ![3, 2, 0, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![3, 0, 2, 1] ![1, 3, 2, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![3, 1, 0, 2] ![2, 1, 3, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 2, 3, 1] ![0, 3, 1, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 3, 1, 2] ![0, 2, 3, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![1, 0, 2, 3] ![1, 0, 2, 3]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

/-- The paper's array for `d = 3` (rows `σ_S - 1`). -/
def rowsThree : Finset (Equiv.Perm (Fin 6)) :=
  {pm ![3, 4, 5, 2, 1, 0] ![5, 4, 3, 0, 1, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![3, 5, 1, 4, 2, 0] ![5, 2, 4, 0, 3, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![4, 5, 2, 0, 3, 1] ![3, 5, 2, 4, 0, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![4, 5, 2, 1, 0, 3] ![4, 3, 2, 5, 0, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![4, 0, 3, 5, 2, 1] ![1, 5, 4, 2, 0, 3]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![5, 0, 4, 1, 3, 2] ![1, 3, 5, 4, 2, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![5, 1, 4, 2, 0, 3] ![4, 1, 3, 5, 2, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![5, 1, 0, 3, 4, 2] ![2, 1, 5, 3, 4, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![5, 2, 0, 4, 1, 3] ![2, 4, 1, 5, 3, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![5, 2, 1, 0, 3, 4] ![3, 2, 1, 4, 5, 0]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 3, 4, 5, 2, 1] ![0, 5, 4, 1, 2, 3]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 3, 5, 1, 4, 2] ![0, 3, 5, 1, 4, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 4, 5, 2, 1, 3] ![0, 4, 3, 5, 1, 2]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 4, 1, 3, 5, 2] ![0, 2, 5, 3, 1, 4]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![0, 5, 1, 4, 2, 3] ![0, 2, 4, 5, 3, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![1, 5, 2, 0, 3, 4] ![3, 0, 2, 4, 5, 1]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![1, 0, 3, 4, 5, 2] ![1, 0, 5, 2, 3, 4]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![1, 0, 3, 5, 2, 4] ![1, 0, 4, 2, 5, 3]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![2, 0, 4, 1, 3, 5] ![1, 3, 0, 4, 2, 5]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl),
    pm ![2, 1, 0, 3, 4, 5] ![2, 1, 0, 3, 4, 5]
      (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)}

set_option maxRecDepth 100000 in
theorem P_two_one : P 2 1 = 2 :=
  P_eq_of (array_card_le_choose 1) rowsOne (by unfold IsChebArray; decide) (by decide)

set_option maxRecDepth 100000 in
theorem P_four_two : P 4 2 = 6 :=
  P_eq_of (array_card_le_choose 2) rowsTwo (by unfold IsChebArray; decide) (by decide)

set_option maxRecDepth 100000 in
theorem P_six_three : P 6 3 = 20 :=
  P_eq_of (array_card_le_choose 3) rowsThree (by unfold IsChebArray; decide) (by decide)
theorem cast_card_filter_range (L : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((Finset.range L).filter p).card : ℤ) = ∑ i ∈ Finset.range L, if p i then (1 : ℤ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem ordered_paths_arch (A B : ℕ → ℤ) (L : ℕ) (h : ℤ)
    (hA : ∀ i < L, A (i + 1) = A i + 1 ∨ A (i + 1) = A i - 1)
    (hB : ∀ i < L, B (i + 1) = B i + 1 ∨ B (i + 1) = B i - 1)
    (hAB : ∀ i ≤ L, A i ≤ B i) (hAL : A L = A 0 - 1) (hBL : B L = B 0 + 1) :
    upCount A L h ≤ downCount B L h := by
  -- indicator of an up-step at level `≥ h` and of a down-step at level `≥ h + 1`
  let u : (ℕ → ℤ) → ℕ → ℤ := fun X i => if X (i + 1) = X i + 1 ∧ h ≤ X i then 1 else 0
  let w : (ℕ → ℤ) → ℕ → ℤ := fun X i => if X (i + 1) = X i - 1 ∧ h + 1 ≤ X i then 1 else 0
  have step : ∀ X : ℕ → ℤ, ∀ i, (X (i + 1) = X i + 1 ∨ X (i + 1) = X i - 1) →
      u X i - w X i = max (X (i + 1)) h - max (X i) h := by
    intro X i hX
    simp only [u, w, max_def]
    rcases hX with hX | hX <;> split_ifs <;> omega
  have tele : ∀ X : ℕ → ℤ, (∀ i < L, X (i + 1) = X i + 1 ∨ X (i + 1) = X i - 1) →
      ∑ i ∈ Finset.range L, (u X i - w X i) = max (X L) h - max (X 0) h := by
    intro X hX
    rw [Finset.sum_congr rfl fun i hi => step X i (hX i (Finset.mem_range.1 hi))]
    exact Finset.sum_range_sub (fun i => max (X i) h) L
  have edge : ∀ i < L, u A i + w A i ≤ u B i + w B i := by
    intro i hi
    have h0 := hAB i hi.le
    have h1 := hAB (i + 1) hi
    simp only [u, w]
    rcases hA i hi with ha | ha <;> rcases hB i hi with hb | hb <;> split_ifs <;> omega
  have hU : (upCount A L h : ℤ) = ∑ i ∈ Finset.range L, u A i := by
    unfold upCount
    rw [cast_card_filter_range]
  have hD : (downCount B L h : ℤ) = ∑ i ∈ Finset.range L, w B i := by
    unfold downCount
    rw [cast_card_filter_range]
  have tA := tele A hA
  have tB := tele B hB
  rw [Finset.sum_sub_distrib] at tA tB
  have hE : ∑ i ∈ Finset.range L, (u A i + w A i) ≤ ∑ i ∈ Finset.range L, (u B i + w B i) :=
    Finset.sum_le_sum fun i hi => edge i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hE
  have mA : max (A L) h - max (A 0) h ≤ 0 := by
    rw [hAL]; simp only [max_def]; split_ifs <;> omega
  have mB : max (B L) h - max (B 0) h ≤ 1 := by
    rw [hBL]; simp only [max_def]; split_ifs <;> omega
  have : (upCount A L h : ℤ) ≤ downCount B L h := by
    rw [hU, hD]
    omega
  exact_mod_cast this
theorem upRank_le (d : ℕ) (S : Finset ℕ) (hcard : S.card = d)
    (x : ℕ) (hx : x ∈ S) : upRank d S x ≤ d := by
  unfold upRank
  have hsub : ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
      (stepPath S y < stepPath S x ∨ (stepPath S y = stepPath S x ∧ x < y))) ⊆ S.erase x := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    refine Finset.mem_erase.2 ⟨?_, hy.2.1⟩
    rintro rfl
    rcases hy.2.2 with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx, hcard] at this
  have hd : 1 ≤ d := hcard ▸ Finset.card_pos.2 ⟨x, hx⟩
  omega

theorem downRank_le (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d)) (hcard : S.card = d)
    (x : ℕ) (hx : x < 2 * d) (hxS : x ∉ S) : downRank d S x ≤ d := by
  unfold downRank
  have hsub : ((Finset.range (2 * d)).filter fun y => y ∉ S ∧
      (stepPath S y < stepPath S x ∨ (stepPath S y = stepPath S x ∧ y < x))) ⊆
      ((Finset.range (2 * d)) \ S).erase x := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_sdiff.2 ⟨hy.1, hy.2.1⟩⟩
    rintro rfl
    rcases hy.2.2 with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hx, hxS⟩),
    Finset.card_sdiff_of_subset hS, Finset.card_range, hcard] at this
  omega

theorem sigmaS_gt_iff (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) (x : ℕ) (hx : x < 2 * d) :
    d < sigmaS d S x ↔ x ∈ S := by
  unfold sigmaS
  by_cases hxS : x ∈ S
  · simp only [hxS, if_true, iff_true]
    unfold upRank
    omega
  · simp only [hxS, if_false, iff_false, not_lt]
    exact downRank_le d S hS hcard x hx hxS

/-- Ranks of distinct up-steps differ (the up-step order is a strict total order). -/
theorem upRank_lt (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d)) (x y : ℕ)
    (hx : x ∈ S) :
    (stepPath S x < stepPath S y ∨ (stepPath S x = stepPath S y ∧ y < x)) →
    upRank d S x < upRank d S y := by
  intro hlt
  unfold upRank
  have hsub : ((Finset.range (2 * d)).filter fun z => z ∈ S ∧
      (stepPath S z < stepPath S x ∨ (stepPath S z = stepPath S x ∧ x < z))) ⊂
      ((Finset.range (2 * d)).filter fun z => z ∈ S ∧
      (stepPath S z < stepPath S y ∨ (stepPath S z = stepPath S y ∧ y < z))) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨hS hx, hx, hlt⟩
      · simp only [Finset.mem_filter, not_and]
        intro _ _ h
        rcases h with h | h
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h.2
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, hz.2.1, ?_⟩
      rcases hz.2.2 with h | h <;> rcases hlt with h' | h' <;> omega
  have := Finset.card_lt_card hsub
  omega

theorem downRank_lt (d : ℕ) (S : Finset ℕ) (x y : ℕ) (hx2 : x < 2 * d) (hx : x ∉ S) :
    (stepPath S x < stepPath S y ∨ (stepPath S x = stepPath S y ∧ x < y)) →
    downRank d S x < downRank d S y := by
  intro hlt
  unfold downRank
  have hsub : ((Finset.range (2 * d)).filter fun z => z ∉ S ∧
      (stepPath S z < stepPath S x ∨ (stepPath S z = stepPath S x ∧ z < x))) ⊂
      ((Finset.range (2 * d)).filter fun z => z ∉ S ∧
      (stepPath S z < stepPath S y ∨ (stepPath S z = stepPath S y ∧ z < y))) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨Finset.mem_range.2 hx2, hx, hlt⟩
      · simp only [Finset.mem_filter, not_and]
        intro _ _ h
        rcases h with h | h
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h.2
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, hz.2.1, ?_⟩
      rcases hz.2.2 with h | h <;> rcases hlt with h' | h' <;> omega
  have := Finset.card_lt_card hsub
  omega

theorem sigmaS_injOn (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) : Set.InjOn (sigmaS d S) (Finset.range (2 * d) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  by_contra hne
  have hgx := sigmaS_gt_iff d S hS hcard x hx
  have hgy := sigmaS_gt_iff d S hS hcard y hy
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · unfold sigmaS at hxy
    simp only [hxS, hyS, if_true] at hxy
    have key : upRank d S x ≠ upRank d S y := by
      rcases lt_trichotomy (stepPath S x) (stepPath S y) with h | h | h
      · exact (upRank_lt d S hS x y hxS (Or.inl h)).ne
      · rcases lt_or_gt_of_ne hne with h' | h'
        · exact (upRank_lt d S hS y x hyS (Or.inr ⟨h.symm, h'⟩)).ne'
        · exact (upRank_lt d S hS x y hxS (Or.inr ⟨h, h'⟩)).ne
      · exact (upRank_lt d S hS y x hyS (Or.inl h)).ne'
    omega
  · have := hgx.2 hxS
    have := hgy.not.2 hyS
    omega
  · have := hgy.2 hyS
    have := hgx.not.2 hxS
    omega
  · unfold sigmaS at hxy
    simp only [hxS, hyS, if_false] at hxy
    have key : downRank d S x ≠ downRank d S y := by
      rcases lt_trichotomy (stepPath S x) (stepPath S y) with h | h | h
      · exact (downRank_lt d S x y hx hxS (Or.inl h)).ne
      · rcases lt_or_gt_of_ne hne with h' | h'
        · exact (downRank_lt d S x y hx hxS (Or.inr ⟨h, h'⟩)).ne
        · exact (downRank_lt d S y x hy hyS (Or.inr ⟨h.symm, h'⟩)).ne'
      · exact (downRank_lt d S y x hy hyS (Or.inl h)).ne'
    exact key hxy

theorem sigmaS_image (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) :
    (Finset.range (2 * d)).image (sigmaS d S) = Finset.Icc 1 (2 * d) := by
  have hsub : (Finset.range (2 * d)).image (sigmaS d S) ⊆ Finset.Icc 1 (2 * d) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hx' := Finset.mem_range.1 hx
    rw [Finset.mem_Icc]
    unfold sigmaS
    split_ifs with hxS
    · have := upRank_le d S hcard x hxS
      unfold upRank at this ⊢
      omega
    · have := downRank_le d S hS hcard x hx' hxS
      unfold downRank at this ⊢
      omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn (sigmaS_injOn d S hS hcard), Nat.card_Icc, Finset.card_range]
  omega
theorem stepPath_zero (S : Finset ℕ) : stepPath S 0 = 0 := by
  simp [stepPath]

theorem stepPath_succ (S : Finset ℕ) (x : ℕ) :
    stepPath S (x + 1) = stepPath S x + if x ∈ S then 1 else -1 := by
  simp [stepPath, Finset.sum_range_succ]

theorem stepPath_parity (S : Finset ℕ) (i : ℕ) : Even (stepPath S i - i) := by
  induction i with
  | zero => simp [stepPath_zero]
  | succ n ih =>
    rw [stepPath_succ]
    obtain ⟨k, hk⟩ := ih
    split_ifs
    · exact ⟨k, by push_cast; omega⟩
    · exact ⟨k - 1, by push_cast; omega⟩

theorem stepPath_end (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) : stepPath S (2 * d) = 0 := by
  unfold stepPath
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hS, hcard]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * d))
    (fun x => x ∈ S)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS, hcard, Finset.card_range] at h
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  have : ((Finset.range (2 * d)).filter fun x => x ∉ S).card = d := by omega
  rw [this]
  ring

/-- Splitting the up-steps of `S` around a fixed up-step `t`. -/
theorem upRank_add (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d)) (hcard : S.card = d)
    (t : ℕ) (ht : t ∈ S) :
    upRank d S t + ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
      (stepPath S t < stepPath S y ∨ (stepPath S y = stepPath S t ∧ y < t))).card = d := by
  unfold upRank
  set P := stepPath S
  have hpart : (S.filter fun y => P y < P t ∨ (P y = P t ∧ t < y)).card +
      (S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hpart2 : ((S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).filter
      fun y => y = t).card + ((S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).filter
      fun y => ¬ y = t).card = (S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).card :=
    Finset.card_filter_add_card_filter_not _
  have e1 : ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
      (P y < P t ∨ (P y = P t ∧ t < y))) = S.filter fun y => P y < P t ∨ (P y = P t ∧ t < y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_range.1 (hS h1), h1, h2⟩
  have e2 : ((S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).filter fun y => y = t)
      = {t} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; exact ⟨⟨ht, by omega⟩, rfl⟩
  have e3 : ((S.filter fun y => ¬ (P y < P t ∨ (P y = P t ∧ t < y))).filter fun y => ¬ y = t)
      = ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
        (P t < P y ∨ (P y = P t ∧ y < t))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Finset.mem_range.1 (hS h1), h1, ?_⟩
      omega
    · rintro ⟨_, h1, h2⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rintro rfl
      omega
  rw [e1]
  rw [e2, Finset.card_singleton, e3] at hpart2
  omega

/-- Splitting the down-steps of `T` around a fixed down-step `t`. -/
theorem downRank_add (d : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range (2 * d)) (hcard : T.card = d)
    (t : ℕ) (ht2 : t < 2 * d) (ht : t ∉ T) :
    downRank d T t + ((Finset.range (2 * d)).filter fun y => y ∉ T ∧
      (stepPath T t < stepPath T y ∨ (stepPath T y = stepPath T t ∧ t < y))).card = d := by
  unfold downRank
  set Q := stepPath T
  set C := (Finset.range (2 * d)).filter fun y => y ∉ T
  have hC : C.card = d := by
    have h : ((Finset.range (2 * d)).filter fun y => y ∈ T).card + C.card = 2 * d := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT, hcard] at h
    omega
  have htC : t ∈ C := Finset.mem_filter.2 ⟨Finset.mem_range.2 ht2, ht⟩
  have hpart : (C.filter fun y => Q y < Q t ∨ (Q y = Q t ∧ y < t)).card +
      (C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have hpart2 : ((C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).filter
      fun y => y = t).card + ((C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).filter
      fun y => ¬ y = t).card = (C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).card :=
    Finset.card_filter_add_card_filter_not _
  have e1 : ((Finset.range (2 * d)).filter fun y => y ∉ T ∧
      (Q y < Q t ∨ (Q y = Q t ∧ y < t))) = C.filter fun y => Q y < Q t ∨ (Q y = Q t ∧ y < t) := by
    rw [Finset.filter_filter]
  have e2 : ((C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).filter fun y => y = t)
      = {t} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; exact ⟨⟨htC, by omega⟩, rfl⟩
  have e3 : ((C.filter fun y => ¬ (Q y < Q t ∨ (Q y = Q t ∧ y < t))).filter fun y => ¬ y = t)
      = ((Finset.range (2 * d)).filter fun y => y ∉ T ∧
        (Q t < Q y ∨ (Q y = Q t ∧ t < y))) := by
    ext y
    simp only [C, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      refine ⟨h0, h1, ?_⟩
      rcases lt_trichotomy y t with h | h | h
      · omega
      · exact absurd h h3
      · omega
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨⟨h0, h1⟩, by omega⟩, ?_⟩
      rintro rfl
      omega
  rw [e1]
  rw [e2, Finset.card_singleton, e3] at hpart2
  omega
/-- Deleting position `t`: a count over `[0, L)` equals a count over `[0, L+1)` after
shifting the indices `≥ t` up by one. -/
theorem card_shift (t L : ℕ) (ht : t ≤ L) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h1 : ∀ i < t, p i ↔ q i) (h2 : ∀ i, t ≤ i → i < L → (p i ↔ q (i + 1))) (hqt : ¬ q t) :
    ((Finset.range L).filter p).card = ((Finset.range (L + 1)).filter q).card := by
  refine Finset.card_nbij' (fun i => if i < t then i else i + 1)
    (fun j => if j < t then j else j - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    split_ifs with h
    · exact ⟨by omega, (h1 i h).1 hi.2⟩
    · exact ⟨by omega, (h2 i (by omega) hi.1).1 hi.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    split_ifs with h
    · exact ⟨by omega, (h1 j h).2 hj.2⟩
    · have hjt : j ≠ t := by rintro rfl; exact hqt hj.2
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine ⟨by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      exact (h2 k (by omega) (by omega)).2 hj.2
  · intro i _
    simp only
    split_ifs <;> omega
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    have hjt : j ≠ t := by rintro rfl; exact hqt hj.2
    simp only
    split_ifs <;> omega

theorem step_up_iff (S : Finset ℕ) (x : ℕ) :
    stepPath S (x + 1) = stepPath S x + 1 ↔ x ∈ S := by
  rw [stepPath_succ]
  split_ifs with h <;> simp [h]

theorem step_down_iff (S : Finset ℕ) (x : ℕ) :
    stepPath S (x + 1) = stepPath S x - 1 ↔ x ∉ S := by
  rw [stepPath_succ]
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]; omega
  · simp only [h, not_false_eq_true, iff_true]; omega

theorem step_unit (S : Finset ℕ) (x : ℕ) :
    stepPath S (x + 1) = stepPath S x + 1 ∨ stepPath S (x + 1) = stepPath S x - 1 := by
  rw [stepPath_succ]
  split_ifs <;> omega
/-- The distance step of Theorem 5, for the orientation in which `P_S - P_T` reaches `2`. -/
theorem far_one_side (d : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hT : T ⊆ Finset.range (2 * d)) (hSc : S.card = d) (hTc : T.card = d)
    (i0 : ℕ) (hi0 : i0 ≤ 2 * d) (h2 : stepPath T i0 + 2 ≤ stepPath S i0) :
    ∃ t < 2 * d, t ∈ S ∧ t ∉ T ∧ downRank d T t ≤ upRank d S t := by
  classical
  set P := stepPath S with hPdef
  set Q := stepPath T with hQdef
  -- the maximum `M` of `Δ = P - Q` on `[0, 2d]`
  obtain ⟨i1, hi1, hmax⟩ := Finset.exists_max_image (Finset.range (2 * d + 1))
    (fun i => P i - Q i) ⟨i0, Finset.mem_range.2 (by omega)⟩
  have hmax' : ∀ i ≤ 2 * d, P i - Q i ≤ P i1 - Q i1 :=
    fun i hi => hmax i (Finset.mem_range.2 (by omega))
  have hi1' : i1 ≤ 2 * d := by have := Finset.mem_range.1 hi1; omega
  have hM2 : 2 ≤ P i1 - Q i1 := by have := hmax' i0 hi0; omega
  have hP0 : P 0 = 0 := stepPath_zero S
  have hQ0 : Q 0 = 0 := stepPath_zero T
  have heven : ∀ i, ∃ r, P i - Q i = r + r := by
    intro i
    obtain ⟨a, ha⟩ : Even (P i - i) := stepPath_parity S i
    obtain ⟨b, hb⟩ : Even (Q i - i) := stepPath_parity T i
    exact ⟨a - b, by omega⟩
  have hex : ∃ x, P (x + 1) - Q (x + 1) = P i1 - Q i1 :=
    ⟨i1 - 1, by
      have : i1 ≠ 0 := by rintro rfl; omega
      rw [Nat.sub_add_cancel (by omega)]⟩
  set t := Nat.find hex with htdef
  have ht : P (t + 1) - Q (t + 1) = P i1 - Q i1 := Nat.find_spec hex
  have htmin : ∀ x < t, P (x + 1) - Q (x + 1) ≠ P i1 - Q i1 := fun x hx => Nat.find_min hex hx
  have ht2 : t < 2 * d := by
    have : t ≤ i1 - 1 := Nat.find_min' hex (by
      have : i1 ≠ 0 := by rintro rfl; omega
      rw [Nat.sub_add_cancel (by omega)])
    have : i1 ≠ 0 := by rintro rfl; omega
    omega
  have hbelow : ∀ i ≤ t, P i - Q i ≤ P i1 - Q i1 - 2 := by
    intro i hi
    obtain ⟨r, hr⟩ := heven i
    obtain ⟨r1, hr1⟩ := heven i1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hne := htmin j (by omega)
      have hle := hmax' (j + 1) (by omega)
      omega
  have hPt : P (t + 1) = P t + if t ∈ S then 1 else -1 := stepPath_succ S t
  have hQt : Q (t + 1) = Q t + if t ∈ T then 1 else -1 := stepPath_succ T t
  have uP : ∀ x, (P (x + 1) = P x + 1 ∨ P (x + 1) = P x - 1) := step_unit S
  have uQ : ∀ x, (Q (x + 1) = Q x + 1 ∨ Q (x + 1) = Q x - 1) := step_unit T
  have suP : ∀ x, (P (x + 1) = P x + 1 ↔ x ∈ S) := step_up_iff S
  have sdQ : ∀ x, (Q (x + 1) = Q x - 1 ↔ x ∉ T) := step_down_iff T
  have htS : t ∈ S := by
    by_contra h
    simp only [h, if_false] at hPt
    have := hbelow t le_rfl
    split_ifs at hQt <;> omega
  have htT : t ∉ T := by
    intro h
    simp only [h, if_true] at hQt
    simp only [htS, if_true] at hPt
    have := hbelow t le_rfl
    omega
  simp only [htS, if_true] at hPt
  simp only [htT, if_false] at hQt
  -- the two paths of the proof, with step `t` deleted
  set s := P i1 - Q i1 - 2 with hsdef
  set h := P t with hhdef
  have hd : 1 ≤ d := by omega
  set L := 2 * d - 1 with hLdef
  have hL : L + 1 = 2 * d := by omega
  let A : ℕ → ℤ := fun i => if i ≤ t then P i else P (i + 1) - 1
  let B : ℕ → ℤ := fun i => if i ≤ t then Q i + s else Q (i + 1) + s + 1
  have hAle : ∀ i ≤ t, A i = P i := fun i hi => if_pos hi
  have hBle : ∀ i ≤ t, B i = Q i + s := fun i hi => if_pos hi
  have hAge : ∀ i, t ≤ i → A i = P (i + 1) - 1 := by
    intro i hi
    show (if i ≤ t then P i else P (i + 1) - 1) = P (i + 1) - 1
    split_ifs with h'
    · have : i = t := by omega
      subst this
      omega
    · rfl
  have hBge : ∀ i, t ≤ i → B i = Q (i + 1) + s + 1 := by
    intro i hi
    show (if i ≤ t then Q i + s else Q (i + 1) + s + 1) = Q (i + 1) + s + 1
    split_ifs with h'
    · have : i = t := by omega
      subst this
      omega
    · rfl
  have hAstep : ∀ i < L, A (i + 1) = A i + 1 ∨ A (i + 1) = A i - 1 := by
    intro i _
    by_cases hi : i + 1 ≤ t
    · rw [hAle _ hi, hAle _ (by omega)]
      exact uP i
    · rw [hAge _ (by omega), hAge _ (by omega)]
      rcases uP (i + 1) with e | e
      · left; omega
      · right; omega
  have hBstep : ∀ i < L, B (i + 1) = B i + 1 ∨ B (i + 1) = B i - 1 := by
    intro i _
    by_cases hi : i + 1 ≤ t
    · rw [hBle _ hi, hBle _ (by omega)]
      rcases uQ i with e | e
      · left; omega
      · right; omega
    · rw [hBge _ (by omega), hBge _ (by omega)]
      rcases uQ (i + 1) with e | e
      · left; omega
      · right; omega
  have hAB : ∀ i ≤ L, A i ≤ B i := by
    intro i hi
    by_cases hit : i ≤ t
    · rw [hAle _ hit, hBle _ hit]
      have := hbelow i hit
      omega
    · rw [hAge _ (by omega), hBge _ (by omega)]
      have := hmax' (i + 1) (by omega)
      omega
  have hPend : P (2 * d) = 0 := stepPath_end d S hS hSc
  have hQend : Q (2 * d) = 0 := stepPath_end d T hT hTc
  have hAL : A L = A 0 - 1 := by
    rw [hAge L (by omega), hAle 0 (Nat.zero_le _), hL, hPend, hP0]
  have hBL : B L = B 0 + 1 := by
    rw [hBge L (by omega), hBle 0 (Nat.zero_le _), hL, hQend, hQ0]
  have key := ordered_paths_arch A B L h hAstep hBstep hAB hAL hBL
  -- identify the two counts with the numbers of steps ranked above `t`
  have hU : upCount A L h = ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
      (P t < P y ∨ (P y = P t ∧ y < t))).card := by
    unfold upCount
    rw [← hL]
    refine card_shift t L (by omega) _ _ ?_ ?_ ?_
    · intro i hi
      rw [hAle _ (by omega), hAle _ hi.le, suP]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_⟩
        rcases lt_or_eq_of_le h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4.symm, hi⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_⟩
        rcases h3 with h4 | h4
        · exact h4.le
        · exact h4.1.ge
    · intro i hi _
      rw [hAge _ (by omega), hAge _ hi]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨(suP (i + 1)).1 (by omega), Or.inl (by omega)⟩
      · rintro ⟨h1, h3⟩
        have := (suP (i + 1)).2 h1
        refine ⟨by omega, ?_⟩
        rcases h3 with h4 | h4
        · omega
        · omega
    · rintro ⟨_, h3⟩
      rcases h3 with h4 | h4
      · exact lt_irrefl _ h4
      · exact lt_irrefl _ h4.2
  have hD : downCount B L h = ((Finset.range (2 * d)).filter fun y => y ∉ T ∧
      (Q t < Q y ∨ (Q y = Q t ∧ t < y))).card := by
    unfold downCount
    rw [← hL]
    have hst : s = h - Q t := by
      have := hbelow t le_rfl
      omega
    refine card_shift t L (by omega) _ _ ?_ ?_ ?_
    · intro i hi
      rw [hBle _ (by omega), hBle _ hi.le]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨(sdQ i).1 (by omega), Or.inl (by omega)⟩
      · rintro ⟨h1, h3⟩
        have := (sdQ i).2 h1
        refine ⟨by omega, ?_⟩
        rcases h3 with h4 | h4
        · omega
        · omega
    · intro i hi _
      rw [hBge _ (by omega), hBge _ hi]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨(sdQ (i + 1)).1 (by omega), ?_⟩
        rcases lt_or_eq_of_le (show Q t ≤ Q (i + 1) by omega) with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4.symm, by omega⟩
      · rintro ⟨h1, h3⟩
        have := (sdQ (i + 1)).2 h1
        refine ⟨by omega, ?_⟩
        rcases h3 with h4 | h4
        · omega
        · omega
    · rintro ⟨_, h3⟩
      rcases h3 with h4 | h4
      · exact lt_irrefl _ h4
      · exact lt_irrefl _ h4.2
  have eU : upRank d S t + ((Finset.range (2 * d)).filter fun y => y ∈ S ∧
      (P t < P y ∨ (P y = P t ∧ y < t))).card = d := upRank_add d S hS hSc t htS
  have eD : downRank d T t + ((Finset.range (2 * d)).filter fun y => y ∉ T ∧
      (Q t < Q y ∨ (Q y = Q t ∧ t < y))).card = d := downRank_add d T hT hTc t ht2 htT
  refine ⟨t, ht2, htS, htT, ?_⟩
  rw [hU] at key
  rw [hD] at key
  omega
theorem sigmaS_far (d : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hT : T ⊆ Finset.range (2 * d)) (hSc : S.card = d) (hTc : T.card = d) (hST : S ≠ T) :
    ∃ x < 2 * d, d ≤ Nat.dist (sigmaS d S x) (sigmaS d T x) := by
  -- the two paths differ somewhere
  have hdiff : ∃ i ≤ 2 * d, stepPath S i ≠ stepPath T i := by
    by_contra hcon
    push Not at hcon
    apply hST
    ext x
    by_cases hx : x < 2 * d
    · rw [← step_up_iff S x, ← step_up_iff T x, hcon x hx.le, hcon (x + 1) hx]
    · constructor
      · intro h; exact absurd (Finset.mem_range.1 (hS h)) hx
      · intro h; exact absurd (Finset.mem_range.1 (hT h)) hx
  obtain ⟨i, hi, hne⟩ := hdiff
  obtain ⟨a, ha⟩ := stepPath_parity S i
  obtain ⟨b, hb⟩ := stepPath_parity T i
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht2, htT, htS, hle⟩ :=
      far_one_side d T S hT hS hTc hSc i hi (by omega)
    refine ⟨t, ht2, ?_⟩
    unfold sigmaS
    simp only [htS, htT, if_true, if_false]
    unfold Nat.dist
    omega
  · obtain ⟨t, ht2, htS, htT, hle⟩ :=
      far_one_side d S T hS hT hSc hTc i hi (by omega)
    refine ⟨t, ht2, ?_⟩
    unfold sigmaS
    simp only [htS, htT, if_true, if_false]
    unfold Nat.dist
    omega

/-- The value table `x ↦ σ_S(x) - 1` as a function on `Fin (2d)`. -/
theorem sigmaS_bound (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) (x : ℕ) (hx : x < 2 * d) :
    1 ≤ sigmaS d S x ∧ sigmaS d S x ≤ 2 * d := by
  have : sigmaS d S x ∈ Finset.Icc 1 (2 * d) := by
    rw [← sigmaS_image d S hS hcard]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hx)
  exact Finset.mem_Icc.1 this

theorem diagonal_lower_bound (d : ℕ) (hd : 1 ≤ d) : (2 * d).choose d ≤ P (2 * d) d := by
  classical
  -- the construction works for every `d`; the hypothesis `1 ≤ d` is the paper's
  have _hd := hd
  let D := Finset.powersetCard d (Finset.range (2 * d))
  have hmemD : ∀ S ∈ D, S ⊆ Finset.range (2 * d) ∧ S.card = d := fun S hS =>
    Finset.mem_powersetCard.1 hS
  let f : Finset ℕ → Fin (2 * d) → Fin (2 * d) := fun S x =>
    if h : S ∈ D then
      ⟨sigmaS d S x - 1, by
        have := sigmaS_bound d S (hmemD S h).1 (hmemD S h).2 x x.isLt
        omega⟩
    else x
  have hfval : ∀ S ∈ D, ∀ x : Fin (2 * d), ((f S x : Fin (2 * d)) : ℕ) = sigmaS d S x - 1 := by
    intro S hS x
    simp only [f, dif_pos hS]
  have hinj : ∀ S, Function.Injective (f S) := by
    intro S x y hxy
    by_cases hS : S ∈ D
    · have h1 := hfval S hS x
      have h2 := hfval S hS y
      have hx := sigmaS_bound d S (hmemD S hS).1 (hmemD S hS).2 x x.isLt
      have hy := sigmaS_bound d S (hmemD S hS).1 (hmemD S hS).2 y y.isLt
      have heq : sigmaS d S x = sigmaS d S y := by
        rw [hxy] at h1
        omega
      exact Fin.ext (sigmaS_injOn d S (hmemD S hS).1 (hmemD S hS).2
        (by simp [x.isLt]) (by simp [y.isLt]) heq)
    · simpa [f, dif_neg hS] using hxy
  let σ : Finset ℕ → Equiv.Perm (Fin (2 * d)) := fun S =>
    Equiv.ofBijective (f S) (Finite.injective_iff_bijective.1 (hinj S))
  have hσ : ∀ S x, σ S x = f S x := fun _ _ => rfl
  let A := D.image σ
  have hσinj : Set.InjOn σ (D : Set (Finset ℕ)) := by
    intro S hS T hT hST
    have hS' := hmemD S hS
    have hT' := hmemD T hT
    ext x
    by_cases hx : x < 2 * d
    · have e := congrArg (fun τ : Equiv.Perm (Fin (2 * d)) => ((τ ⟨x, hx⟩ : Fin (2 * d)) : ℕ)) hST
      simp only [hσ, hfval S hS, hfval T hT] at e
      have bS := sigmaS_bound d S hS'.1 hS'.2 x hx
      have bT := sigmaS_bound d T hT'.1 hT'.2 x hx
      rw [← sigmaS_gt_iff d S hS'.1 hS'.2 x hx, ← sigmaS_gt_iff d T hT'.1 hT'.2 x hx]
      omega
    · constructor
      · intro h; exact absurd (Finset.mem_range.1 (hS'.1 h)) hx
      · intro h; exact absurd (Finset.mem_range.1 (hT'.1 h)) hx
  have hcardA : A.card = (2 * d).choose d := by
    rw [Finset.card_image_of_injOn hσinj, Finset.card_powersetCard, Finset.card_range]
  have hA : IsChebArray d A := by
    intro τ hτ τ' hτ' hne
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hτ'
    have hST : S ≠ T := by rintro rfl; exact hne rfl
    have hS' := hmemD S hS
    have hT' := hmemD T hT
    obtain ⟨x, hx, hfar⟩ := sigmaS_far d S T hS'.1 hT'.1 hS'.2 hT'.2 hST
    have bS := sigmaS_bound d S hS'.1 hS'.2 x hx
    have bT := sigmaS_bound d T hT'.1 hT'.2 x hx
    have hle : Nat.dist ((σ S ⟨x, hx⟩ : Fin (2 * d)) : ℕ) ((σ T ⟨x, hx⟩ : Fin (2 * d)) : ℕ)
        ≤ chebDist (σ S) (σ T) :=
      Finset.le_sup (f := fun i => Nat.dist ((σ S i : Fin (2 * d)) : ℕ) ((σ T i : Fin (2 * d)) : ℕ))
        (Finset.mem_univ _)
    simp only [hσ, hfval S hS, hfval T hT] at hle
    unfold Nat.dist at hle hfar
    omega
  rw [← hcardA]
  exact le_P_of (array_card_le_choose d) A hA

theorem diagonal_formula (d : ℕ) (hd : 1 ≤ d) :
    P (2 * d) d = (2 * d).choose d :=
  le_antisymm (diagonal_upper_bound d) (diagonal_lower_bound d hd)
end BBMS2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open BBMS2026 in
theorem solution (A B : ℕ → ℤ) (L : ℕ) (h : ℤ)
    (hA : ∀ i < L, A (i + 1) = A i + 1 ∨ A (i + 1) = A i - 1)
    (hB : ∀ i < L, B (i + 1) = B i + 1 ∨ B (i + 1) = B i - 1)
    (hAB : ∀ i ≤ L, A i ≤ B i) (hAL : A L = A 0 - 1) (hBL : B L = B 0 + 1) :
    upCount A L h ≤ downCount B L h := by
  apply BBMS2026.ordered_paths_arch <;> assumption
