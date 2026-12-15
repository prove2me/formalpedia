-- Prove2me | solution 1 for SSNonExt.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:52:08.686632+00:00
-- url     : https://prove2.me/submissions/fdf3aef2-17ce-4d56-ab80-d799ccdd4945

import Mathlib
import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_fa.hex_a5.Def_SSNonExt_IsPrivate
import Definitions.hex_25.hex_3f.Def_SSNonExt_Supplement_shrN

namespace SSNonExt.Supplement
open SSNonExt

theorem pmf_map_toReal {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X] (P : PMF K) (f : K → X) (x : X) :
    ((P.map f) x).toReal = ∑ k, if f k = x then (P k).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases h : x = f k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · simp

theorem unif_map_toReal {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X] [DecidableEq K] (s : Finset K) (hs : s.Nonempty)
    (f : K → X) (x : X) :
    ((PMF.uniformOfFinset s hs).map f x).toReal = (∑ k ∈ s, if f k = x then (1:ℝ) else 0) / s.card := by
  rw [pmf_map_toReal]
  have : ∀ k, (if f k = x then ((PMF.uniformOfFinset s hs) k).toReal else 0) =
      if k ∈ s then (if f k = x then (1:ℝ) else 0) / s.card else 0 := by
    intro k
    by_cases h1 : f k = x <;> by_cases h2 : k ∈ s <;> simp [h1, h2, PMF.uniformOfFinset_apply]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]

theorem tv_eq_zero_of {X : Type*} [Fintype X] (P Q : PMF X) (h : ∀ x, (P x).toReal = (Q x).toReal) : TV P Q = 0 := by
  unfold TV IsingLTL.BeliefProp.tvDist
  simp [h]

theorem tv_ge_event {X : Type*} [Fintype X] [DecidableEq X] (P Q : PMF X) (E : Finset X) :
    |∑ x ∈ E, ((P x).toReal - (Q x).toReal)| ≤ TV P Q := by
  have hP : ∑ x, (P x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have := P.tsum_coe
    rw [tsum_fintype] at this
    simp [this]
  have hQ : ∑ x, (Q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have := Q.tsum_coe
    rw [tsum_fintype] at this
    simp [this]
  have hsplit : ∑ x, |(P x).toReal - (Q x).toReal| =
      ∑ x ∈ E, |(P x).toReal - (Q x).toReal| + ∑ x ∈ Eᶜ, |(P x).toReal - (Q x).toReal| := by
    rw [← Finset.sum_add_sum_compl E]
  have hz : ∑ x ∈ E, ((P x).toReal - (Q x).toReal) + ∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal) = 0 := by
    rw [Finset.sum_add_sum_compl E, Finset.sum_sub_distrib, hP, hQ]; simp
  have h1 := Finset.abs_sum_le_sum_abs (fun x => (P x).toReal - (Q x).toReal) E
  have h2 := Finset.abs_sum_le_sum_abs (fun x => (P x).toReal - (Q x).toReal) Eᶜ
  have h3 : |∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal)| = |∑ x ∈ E, ((P x).toReal - (Q x).toReal)| := by
    have : ∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal) = -∑ x ∈ E, ((P x).toReal - (Q x).toReal) := by linarith
    rw [this, abs_neg]
  unfold TV IsingLTL.BeliefProp.tvDist
  rw [hsplit]
  linarith


theorem sum_omegaN {b n : ℕ} (φ : KeyN b n → ℝ) (T : Finset (V b)) :
    ∑ k ∈ OmegaN (n := n) T, φ k = ∑ i ∈ T, ∑ c : Fin (n-1), φ (Sum.inl (c,i)) +
      ∑ i ∈ Tᶜ, ∑ j : Fin n, φ (Sum.inr (j,i)) := by
  unfold OmegaN
  rw [Finset.sum_disjSum, Finset.sum_product_right, Finset.sum_product_right]

theorem card_omegaN {b n : ℕ} (T : Finset (V b)) :
    (OmegaN (n := n) T).card = (n-1) * T.card + n * Tᶜ.card := by
  simp [OmegaN, Finset.card_disjSum, Finset.card_product]

theorem hDposAux {b n : ℕ} (hn : 2 ≤ n) (T : Finset (V b)) :
    (0:ℝ) < ((n:ℝ) - 1) * T.card + n * Tᶜ.card := by
  have h := Finset.card_pos.2 (OmegaN_nonempty hn T)
  rw [card_omegaN] at h
  have : (0:ℝ) < (((n-1) * T.card + n * Tᶜ.card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
  exact this

theorem hTaux {b : ℕ} (T G : Finset (V b)) :
    ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) + ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) = T.card := by
  rw [← Finset.sum_add_distrib]
  have : ∀ i ∈ T, ((if i ∈ G then (0:ℝ) else 1) + (if i ∈ G then (1:ℝ) else 0)) = 1 := by
    intro i _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this]; simp

theorem card_V (b : ℕ) (hb : b ≠ 0) : Fintype.card (V b) = 2 ^ b := by
  have := GaloisField.card 2 b hb
  rw [Nat.card_eq_fintype_card] at this
  exact this


/-- count of keys giving a fixed share to party `j` -/
theorem count_share {b n : ℕ} (hn : 2 ≤ n) (α : Fin n → V b) (hα0 : ∀ j, α j ≠ 0) (T : Finset (V b))
    (j : Fin n) (m : V b) (y : Share b) :
    ∑ k ∈ OmegaN (n := n) T, (if shrN α m k j = y then (1:ℝ) else 0) =
      if y.1 = true then (if y.2 ∈ Tᶜ then 1 else 0) else ((n:ℝ) - 1) := by
  rw [sum_omegaN]
  obtain ⟨β, x⟩ := y
  cases β
  · -- untagged
    have hinl : ∀ i, ∑ c : Fin (n-1), (if shrN α m (Sum.inl (c,i)) j = (false, x) then (1:ℝ) else 0)
        = ((n:ℝ) - 1) * (if α j * i + m = x then 1 else 0) := by
      intro i
      simp [shrN]
      split_ifs <;> simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have hinr : ∀ i, ∑ j' : Fin n, (if shrN α m (Sum.inr (j',i)) j = (false, x) then (1:ℝ) else 0)
        = ((n:ℝ) - 1) * (if α j * i + m = x then 1 else 0) := by
      intro i
      have : ∀ j' : Fin n, (if shrN α m (Sum.inr (j',i)) j = (false, x) then (1:ℝ) else 0)
          = (if α j * i + m = x then 1 else 0) - (if j = j' then (if α j * i + m = x then 1 else 0) else 0) := by
        intro j'
        by_cases h : j = j' <;> simp [shrN, h]
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
      split_ifs <;> ring
    simp only [hinl, hinr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, Finset.sum_add_sum_compl]
    have : ∑ i : V b, (if α j * i + m = x then (1:ℝ) else 0) = 1 := by
      have h2 : ∀ i : V b, (if α j * i + m = x then (1:ℝ) else 0) = if i = (x - m) / α j then 1 else 0 := by
        intro i
        have hne := hα0 j
        have : α j * i + m = x ↔ i = (x - m) / α j := by
          rw [eq_div_iff hne]; constructor <;> intro h <;> linear_combination h
        simp only [this]
      simp only [h2]
      simp
    simp [this]
  · have hinl : ∀ i, ∑ c : Fin (n-1), (if shrN α m (Sum.inl (c,i)) j = (true, x) then (1:ℝ) else 0) = 0 := by
      intro i; simp [shrN]
    have hinr : ∀ i, ∑ j' : Fin n, (if shrN α m (Sum.inr (j',i)) j = (true, x) then (1:ℝ) else 0)
        = if i = x then 1 else 0 := by
      intro i
      have : ∀ j' : Fin n, (if shrN α m (Sum.inr (j',i)) j = (true, x) then (1:ℝ) else 0)
          = if j = j' then (if i = x then 1 else 0) else 0 := by
        intro j'
        by_cases h : j = j' <;> simp [shrN, h]
      simp only [this]
      rw [Finset.sum_ite_eq]
      simp
    simp only [hinl, hinr]
    simp


theorem priv_N {b n : ℕ} (hn : 2 ≤ n) (α : Fin n → V b) (hα0 : ∀ j, α j ≠ 0) :
    IsPrivate 2 0 (srcClassN (b := b) hn) (shrN α) := by
  rintro P ⟨T, rfl⟩ J hJ m m'
  have hJ' : J.card = 0 ∨ J.card = 1 := by omega
  rcases hJ' with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    apply le_of_eq
    have : shrJ (shrN α) (∅ : Finset (Fin n)) m = shrJ (shrN α) ∅ m' := by
      funext k ⟨i, hi⟩
      simp at hi
    rw [this]
    exact tv_eq_zero_of _ _ (fun _ => rfl)
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
    apply le_of_eq
    apply tv_eq_zero_of
    intro x
    unfold srcPN
    rw [unif_map_toReal, unif_map_toReal]
    congr 1
    have key : ∀ m : V b, ∑ k ∈ OmegaN (n := n) T, (if shrJ (shrN α) {j} m k = x then (1:ℝ) else 0) =
        ∑ k ∈ OmegaN (n := n) T, (if shrN α m k j = x ⟨j, by simp⟩ then (1:ℝ) else 0) := by
      intro m
      apply Finset.sum_congr rfl
      intro k _
      have : shrJ (shrN α) {j} m k = x ↔ shrN α m k j = x ⟨j, by simp⟩ := by
        constructor
        · intro h
          exact congrFun h ⟨j, by simp⟩
        · intro h
          funext ⟨i, hi⟩
          have : i = j := by simpa using hi
          subst this
          exact h
      simp only [this]
    rw [key m, key m', count_share hn α hα0, count_share hn α hα0]

theorem corr_N {b n : ℕ} (α : Fin n → V b) (hα : Function.Injective α) :
    PerfectlyCorrect 2 (shrN (b := b) α) := by
  intro J hJ
  obtain ⟨j1, h1, j2, h2, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < J.card)
  have hd : α j2 - α j1 ≠ 0 := sub_ne_zero.2 (fun h => hne (hα h.symm))
  refine ⟨fun x =>
    if (x ⟨j1, h1⟩).1 = true then (x ⟨j2, h2⟩).2 - α j2 * (x ⟨j1, h1⟩).2
    else if (x ⟨j2, h2⟩).1 = true then (x ⟨j1, h1⟩).2 - α j1 * (x ⟨j2, h2⟩).2
    else (α j2 * (x ⟨j1, h1⟩).2 - α j1 * (x ⟨j2, h2⟩).2) / (α j2 - α j1), ?_⟩
  intro m k
  rcases k with ⟨c, i⟩ | ⟨j', i⟩
  · simp only [shrJ, shrN]
    simp
    rw [div_eq_iff hd]; ring
  · by_cases e1 : j1 = j'
    · subst e1
      have : j2 ≠ j1 := fun h => hne h.symm
      simp [shrJ, shrN, this]
    · by_cases e2 : j2 = j'
      · subst e2
        simp [shrJ, shrN, e1]
      · simp [shrJ, shrN, e1, e2]
        rw [div_eq_iff hd]; ring

theorem cards_N {b n : ℕ} (hn : 2 ≤ n) (hbn : n < 2 ^ b) :
    Fintype.card (Share b) = 2 ^ (b + 1) ∧ Fintype.card (KeyN b n) = (2 * n - 1) * 2 ^ b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbn; omega
  have hV := card_V b hb
  constructor
  · simp [Share, hV, pow_succ]; ring
  · simp [KeyN, hV]
    have : (n - 1) * 2 ^ b + n * 2 ^ b = (n - 1 + n) * 2 ^ b := by ring
    rw [this]
    congr 1
    omega

theorem item2_N {b n : ℕ} (hn : 2 ≤ n) (hbn : n < 2 ^ b) (T : Finset (V b)) :
    (∃ (Z : Finset (KeyN b n)) (hZ : Z.Nonempty),
      srcPN (b := b) hn T = PMF.uniformOfFinset Z hZ ∧ (n - 1) * 2 ^ b ≤ Z.card ∧ Z.card ≤ n * 2 ^ b) ∧
    (haveI := keyN_nonempty (b := b) hn;
      (b : ℝ) + Real.logb 2 ((n : ℝ) - 1) ≤ minEntropy (srcPN (b := b) hn T)) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbn; omega
  have hV := card_V b hb
  have hTc : T.card + Tᶜ.card = 2 ^ b := by
    rw [Finset.card_add_card_compl, hV]
  have hcard := card_omegaN (n := n) T
  have hlo : (n - 1) * 2 ^ b ≤ (OmegaN (n := n) T).card := by
    rw [hcard, ← hTc, mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le n 1)) _
  have hhi : (OmegaN (n := n) T).card ≤ n * 2 ^ b := by
    rw [hcard, ← hTc]
    have : n - 1 ≤ n := Nat.sub_le n 1
    nlinarith [Nat.zero_le (T.card), Nat.zero_le (Tᶜ.card)]
  refine ⟨⟨OmegaN T, OmegaN_nonempty hn T, rfl, hlo, hhi⟩, ?_⟩
  have := keyN_nonempty (b := b) hn
  have hpos : 0 < (OmegaN (n := n) T).card := Finset.card_pos.2 (OmegaN_nonempty hn T)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun x => (srcPN (b := b) hn T x).toReal) =
      1 / ((OmegaN (n := n) T).card : ℝ) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro x _
      unfold srcPN
      rw [PMF.uniformOfFinset_apply]
      split_ifs
      · simp [ENNReal.toReal_inv]
      · simp
    · obtain ⟨x, hx⟩ := OmegaN_nonempty hn T
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun x => (srcPN (b := b) hn T x).toReal) (Finset.mem_univ x))
      unfold srcPN
      rw [PMF.uniformOfFinset_apply, if_pos hx]
      simp [ENNReal.toReal_inv]
  unfold minEntropy
  rw [hsup, one_div, Real.logb_inv, neg_neg]
  have hpos' : (0:ℝ) < (n:ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (b : ℝ) + Real.logb 2 ((n : ℝ) - 1) = Real.logb 2 ((2:ℝ)^b * ((n:ℝ) - 1)) := by
    rw [Real.logb_mul (by positivity) hpos'.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp
  rw [h1]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have : ((n - 1) * 2 ^ b : ℕ) ≤ (OmegaN (n := n) T).card := hlo
  have h2 : (((n - 1) * 2 ^ b : ℕ) : ℝ) ≤ ((OmegaN (n := n) T).card : ℝ) := by exact_mod_cast this
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h2
  linarith


theorem card_half (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.univ.filter (fun y : Fin ℓ → Bool => y ⟨0, hℓ⟩ = true)).card : ℝ) * 2 = 2 ^ ℓ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  have : (Finset.univ.filter (fun y : Fin (ℓ'+1) → Bool => y ⟨0, hℓ⟩ = true)).card = 2 ^ ℓ' := by
    have h : (Finset.univ.filter (fun y : Fin (ℓ'+1) → Bool => y ⟨0, hℓ⟩ = true)).card =
        (Finset.univ : Finset (Fin ℓ' → Bool)).card := by
      apply Finset.card_bij' (fun y _ => Fin.tail y) (fun z _ => Fin.cons true z)
      case hi => intro y _; simp
      case hj =>
        intro z _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      case left_inv =>
        intro y hy
        have h0 : y ⟨0, hℓ⟩ = true := (Finset.mem_filter.1 hy).2
        have h1 : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        have h00 : y 0 = true := h0
        rw [h00] at h1
        exact h1
      case right_inv => intro z _; simp
    rw [h]; simp
  rw [this]; push_cast; ring

theorem item3_N {b n : ℕ} (hn : 2 ≤ n) (hbn : n < 2 ^ b) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (Ext : KeyN b n → (Fin ℓ → Bool)) :
    ∃ P ∈ srcClassN (b := b) hn,
      1 / (4 * (n : ℝ) - 2) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbn; omega
  have hV := card_V b hb
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  set E : Finset (Fin ℓ → Bool) := Finset.univ.filter (fun y => y ⟨0, hℓ⟩ = true) with hEdef
  have hEc := card_half ℓ hℓ
  -- U(E) = 1/2
  have hU : ∑ x ∈ E, ((PMF.uniformOfFintype (Fin ℓ → Bool)) x).toReal = 1 / 2 := by
    have : ∀ x, ((PMF.uniformOfFintype (Fin ℓ → Bool)) x).toReal = 1 / (2:ℝ) ^ ℓ := by
      intro x
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      simp
    simp only [this]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (0:ℝ) < 2 ^ ℓ := by positivity
    field_simp
    linarith
  -- counts
  let cN : V b → ℕ := fun i => (Finset.univ.filter (fun c : Fin (n-1) => Ext (Sum.inl (c, i)) ∈ E)).card
  let sN : V b → ℕ := fun i => (Finset.univ.filter (fun j : Fin n => Ext (Sum.inr (j, i)) ∈ E)).card
  have hPE : ∀ T : Finset (V b), ∑ x ∈ E, ((srcPN (b := b) hn T).map Ext x).toReal =
      (∑ i ∈ T, (cN i : ℝ) + ∑ i ∈ Tᶜ, (sN i : ℝ)) / ((OmegaN (n := n) T).card : ℝ) := by
    intro T
    unfold srcPN
    simp only [unif_map_toReal]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ k, ∑ x ∈ E, (if Ext k = x then (1:ℝ) else 0) = if Ext k ∈ E then 1 else 0 := by
      intro k; rw [Finset.sum_ite_eq]
    simp only [this]
    rw [sum_omegaN]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      simp [cN, Finset.sum_boole]
    · apply Finset.sum_congr rfl; intro i _
      simp [sN, Finset.sum_boole]
  have hD : ∀ T : Finset (V b), ((OmegaN (n := n) T).card : ℝ) = ((n:ℝ) - 1) * T.card + n * Tᶜ.card := by
    intro T
    rw [card_omegaN]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hDpos : ∀ T : Finset (V b), (0:ℝ) < ((OmegaN (n := n) T).card : ℝ) := by
    intro T
    exact_mod_cast Finset.card_pos.2 (OmegaN_nonempty hn T)
  have hTV : ∀ T : Finset (V b),
      |(∑ i ∈ T, (cN i : ℝ) + ∑ i ∈ Tᶜ, (sN i : ℝ)) / ((OmegaN (n := n) T).card : ℝ) - 1 / 2| ≤
        TV ((srcPN (b := b) hn T).map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
    intro T
    have := tv_ge_event ((srcPN (b := b) hn T).map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) E
    rwa [Finset.sum_sub_distrib, hPE, hU] at this
  -- w
  let w : V b → ℝ := fun i => (cN i : ℝ) - (sN i : ℝ) + 1 / 2
  have hw : ∀ i, 1 / 2 ≤ w i ∨ w i ≤ -(1 / 2) := by
    intro i
    rcases le_or_gt (sN i) (cN i) with h | h
    · left
      have : (sN i : ℝ) ≤ cN i := by exact_mod_cast h
      simp only [w]; linarith
    · right
      have : (cN i : ℝ) + 1 ≤ sN i := by exact_mod_cast h
      simp only [w]; linarith
  by_contra hcon
  push Not at hcon
  set Tp : Finset (V b) := Finset.univ.filter (fun i => 0 < w i) with hTp
  have hc1 := hcon _ ⟨Tp, rfl⟩
  have hc2 := hcon _ ⟨Tpᶜ, rfl⟩
  have h1 := lt_of_le_of_lt (hTV Tp) hc1
  have h2 := lt_of_le_of_lt (hTV Tpᶜ) hc2
  rw [compl_compl] at h2
  have hDp := hDpos Tp
  have hDm := hDpos Tpᶜ
  have hc0 : (0:ℝ) < 1 / (4 * (n:ℝ) - 2) := by
    apply div_pos one_pos; linarith
  have hc : 1 / (4 * (n:ℝ) - 2) * (2 * n - 1) = 1 / 2 := by
    have : (4 * (n:ℝ) - 2) ≠ 0 := by linarith
    field_simp; ring
  set c0 : ℝ := 1 / (4 * (n:ℝ) - 2) with hc0def
  obtain ⟨e1l, e1r⟩ := abs_lt.1 h1
  obtain ⟨e2l, e2r⟩ := abs_lt.1 h2
  have f1 := (div_lt_iff₀ hDp).1 (by linarith : (∑ i ∈ Tp, (cN i : ℝ) + ∑ i ∈ Tpᶜ, (sN i : ℝ)) / ((OmegaN (n := n) Tp).card : ℝ) < 1 / 2 + c0)
  have f2 := (lt_div_iff₀ hDm).1 (by linarith : 1 / 2 - c0 < (∑ i ∈ Tpᶜ, (cN i : ℝ) + ∑ i ∈ Tp, (sN i : ℝ)) / ((OmegaN (n := n) Tpᶜ).card : ℝ))
  have hDp' := hD Tp
  have hDm' := hD Tpᶜ
  rw [compl_compl] at hDm'
  have hcardsum : (Tp.card : ℝ) + (Tpᶜ.card : ℝ) = 2 ^ b := by
    have := Finset.card_add_card_compl Tp
    rw [hV] at this
    exact_mod_cast this
  have hwT : ∑ i ∈ Tp, w i = ∑ i ∈ Tp, (cN i : ℝ) - ∑ i ∈ Tp, (sN i : ℝ) + Tp.card / 2 := by
    simp only [w]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp; ring
  have hwTc : ∑ i ∈ Tpᶜ, w i = ∑ i ∈ Tpᶜ, (cN i : ℝ) - ∑ i ∈ Tpᶜ, (sN i : ℝ) + Tpᶜ.card / 2 := by
    simp only [w]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp; ring
  have hsp : (Tp.card : ℝ) / 2 ≤ ∑ i ∈ Tp, w i := by
    have : ∑ i ∈ Tp, (1/2 : ℝ) ≤ ∑ i ∈ Tp, w i := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : 0 < w i := by simpa [hTp] using hi
      rcases hw i with h | h
      · exact h
      · linarith
    simpa [div_eq_mul_inv, mul_comm] using this
  have hsm : ∑ i ∈ Tpᶜ, w i ≤ -((Tpᶜ.card : ℝ) / 2) := by
    have : ∑ i ∈ Tpᶜ, w i ≤ ∑ i ∈ Tpᶜ, (-(1/2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : ¬ 0 < w i := by simpa [hTp] using hi
      rcases hw i with h | h
      · linarith
      · exact h
    simp at this
    linarith
  have hprod : c0 * ((OmegaN (n := n) Tp).card : ℝ) + c0 * ((OmegaN (n := n) Tpᶜ).card : ℝ) = 1 / 2 * 2 ^ b := by
    rw [hDp', hDm']
    have : ((n:ℝ) - 1) * Tp.card + n * Tpᶜ.card + (((n:ℝ) - 1) * Tpᶜ.card + n * Tp.card) = (2 * n - 1) * ((Tp.card : ℝ) + Tpᶜ.card) := by ring
    rw [← mul_add, this, hcardsum, ← mul_assoc, hc]
  rw [hDp'] at f1
  rw [hDm'] at f2
  nlinarith [hprod, hDp', hDm']


theorem tv_two {X : Type*} [Fintype X] [DecidableEq X] (P Q : PMF X) (x1 x2 : X) (hne : x1 ≠ x2)
    (h : ∀ x, x = x1 ∨ x = x2) :
    TV P Q = |(P x1).toReal - (Q x1).toReal| := by
  have hu : (Finset.univ : Finset X) = {x1, x2} := by
    ext x; simp [h x]
  have hP : (P x1).toReal + (P x2).toReal = 1 := by
    have := P.tsum_coe
    rw [tsum_fintype, hu, Finset.sum_pair hne] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]; simp
  have hQ : (Q x1).toReal + (Q x2).toReal = 1 := by
    have := Q.tsum_coe
    rw [tsum_fintype, hu, Finset.sum_pair hne] at this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), this]; simp
  unfold TV IsingLTL.BeliefProp.tvDist
  rw [hu, Finset.sum_pair hne]
  have : (P x2).toReal - (Q x2).toReal = -((P x1).toReal - (Q x1).toReal) := by linarith
  rw [this, abs_neg]
  ring

noncomputable def gG {b : ℕ} (G : Finset (V b)) : V b → (Fin 1 → Bool) := fun v _ => decide (v ∈ G)

theorem item4_core {b n : ℕ} (hn : 2 ≤ n) (hbn : n < 2 ^ b) (G : Finset (V b)) (hG : G.card * 2 = 2 ^ b)
    (T : Finset (V b)) :
    TV ((srcPN (b := b) hn T).map (gG G ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) =
      |(∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1)) - (∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0))| /
        (2 * ((n:ℝ) * 2 ^ b - (T.card : ℝ))) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbn; omega
  have hV := card_V b hb
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [tv_two _ _ (fun _ => true) (fun _ => false) (by
      intro h; have := congrFun h 0; simp at this) (by
      intro x
      have : x = fun _ => x 0 := by funext i; rw [Fin.fin_one_eq_zero i]
      cases h : x 0
      · right; rw [this, h]
      · left; rw [this, h])]
  have hU : ((PMF.uniformOfFintype (Fin 1 → Bool)) (fun _ => true)).toReal = 1 / 2 := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]; simp
  rw [hU]
  unfold srcPN
  rw [unif_map_toReal]
  -- numerator
  have hnum : ∑ k ∈ OmegaN (n := n) T, (if (gG G ∘ keyIndexN) k = (fun _ => true) then (1:ℝ) else 0) =
      ((n:ℝ) - 1) * (∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0)) + n * (∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0)) := by
    rw [sum_omegaN]
    have e : ∀ i : V b, (gG G (i) = fun _ => true) ↔ i ∈ G := by
      intro i
      constructor
      · intro h; have := congrFun h 0; simpa [gG] using this
      · intro h; funext j; simp [gG, h]
    have hl : ∀ i, ∑ c : Fin (n-1), (if (gG G ∘ keyIndexN) (Sum.inl (c,i) : KeyN b n) = (fun _ => true) then (1:ℝ) else 0)
        = ((n:ℝ) - 1) * (if i ∈ G then 1 else 0) := by
      intro i
      simp only [Function.comp, keyIndexN, e]
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have hr : ∀ i, ∑ j : Fin n, (if (gG G ∘ keyIndexN) (Sum.inr (j,i) : KeyN b n) = (fun _ => true) then (1:ℝ) else 0)
        = (n:ℝ) * (if i ∈ G then 1 else 0) := by
      intro i
      simp only [Function.comp, keyIndexN, e]
      simp
    simp only [hl, hr, ← Finset.mul_sum]
  have hGs : ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) + ∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0) = (G.card : ℝ) := by
    rw [Finset.sum_add_sum_compl]
    simp
  have hGc : (G.card : ℝ) * 2 = 2 ^ b := by exact_mod_cast hG
  have hTc : (T.card : ℝ) + Tᶜ.card = 2 ^ b := by
    have := Finset.card_add_card_compl T
    rw [hV] at this
    exact_mod_cast this
  have hTa : ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) + ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) = T.card := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i ∈ T, ((if i ∈ G then (0:ℝ) else 1) + (if i ∈ G then (1:ℝ) else 0)) = 1 := by
      intro i _; split_ifs <;> simp
    rw [Finset.sum_congr rfl this]; simp
  rw [hnum, card_omegaN]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  set a := ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0)
  set c := ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1)
  have hDpos : (0:ℝ) < ((n:ℝ) - 1) * T.card + n * Tᶜ.card := by
    have h1 := (hDposAux hn T)
    exact h1
  have hTcc : (Tᶜ.card : ℝ) = 2 ^ b - T.card := by linarith
  have hD2 : ((n:ℝ) - 1) * T.card + n * Tᶜ.card = (n:ℝ) * 2 ^ b - T.card := by
    rw [hTcc]; ring
  rw [hD2] at hDpos ⊢
  have hsub : ((n:ℝ) * 2 ^ b - (T.card:ℝ)) ≠ 0 := hDpos.ne'
  have : (((n:ℝ) - 1) * a + n * (∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0))) / ((n:ℝ) * 2 ^ b - T.card) - 1 / 2
      = (c - a) / (2 * ((n:ℝ) * 2 ^ b - T.card)) := by
    have hs : ∑ i ∈ Tᶜ, (if i ∈ G then (1:ℝ) else 0) = G.card - a := by linarith
    rw [hs]
    field_simp
    have : (T.card : ℝ) = c + a := by linarith
    rw [this]
    nlinarith [hGc]
  rw [this, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * ((n:ℝ) * 2 ^ b - T.card))]


theorem item4_N {b n : ℕ} (hn : 2 ≤ n) (hbn : n < 2 ^ b) :
    ∃ g : V b → (Fin 1 → Bool),
        (∀ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤ 1 / (4 * (n : ℝ) - 2)) ∧
        (∃ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) = 1 / (4 * (n : ℝ) - 2)) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbn; omega
  have hV := card_V b hb
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨G, -, hGc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (V (b'+1)))) (n := 2 ^ b')
    (by rw [Finset.card_univ, hV]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hG : G.card * 2 = 2 ^ (b'+1) := by rw [hGc]; ring
  have hGr : (G.card : ℝ) * 2 = 2 ^ (b'+1) := by exact_mod_cast hG
  have hhpos : (0:ℝ) < G.card := by
    have : (0:ℝ) < 2 ^ (b'+1) := by positivity
    linarith
  refine ⟨gG G, ?_, ?_⟩
  · rintro P ⟨T, rfl⟩
    rw [item4_core hn hbn G hG T]
    set a := ∑ i ∈ T, (if i ∈ G then (1:ℝ) else 0) with ha
    set c := ∑ i ∈ T, (if i ∈ G then (0:ℝ) else 1) with hc
    have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hc0 : 0 ≤ c := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hah : a ≤ G.card := by
      calc a ≤ ∑ i : V (b'+1), (if i ∈ G then (1:ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split_ifs <;> norm_num)
        _ = G.card := by simp
    have hch : c ≤ G.card := by
      calc c ≤ ∑ i : V (b'+1), (if i ∈ G then (0:ℝ) else 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split_ifs <;> norm_num)
        _ = G.card := by
            have : ∑ i : V (b'+1), (if i ∈ G then (0:ℝ) else 1) = ((Finset.univ.filter (fun i => i ∉ G)).card : ℝ) := by
              rw [Finset.card_filter]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp_all
            rw [this, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, hV]
            have : G.card ≤ 2 ^ (b'+1) := by omega
            rw [Nat.cast_sub this]
            push_cast; linarith
    have hTcard : (T.card : ℝ) = c + a := by
      have := hTaux T G
      linarith
    have hDp : (0:ℝ) < 2 * ((n:ℝ) * 2 ^ (b'+1) - T.card) := by
      have := hDposAux (b := b'+1) hn T
      have hT : (T.card : ℝ) + Tᶜ.card = 2 ^ (b'+1) := by
        have := Finset.card_add_card_compl T
        rw [hV] at this
        exact_mod_cast this
      nlinarith
    rw [div_le_div_iff₀ hDp (by linarith)]
    rw [one_mul, hTcard, ← hGr]
    have key : |c - a| * (4 * (n:ℝ) - 2) ≤ 2 * ((n:ℝ) * (G.card * 2) - (c + a)) := by
      rcases abs_cases (c - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n) (by linarith : (0:ℝ) ≤ G.card - c),
          mul_nonneg (by linarith : (0:ℝ) ≤ n) (by linarith : (0:ℝ) ≤ G.card - a),
          mul_nonneg (by linarith : (0:ℝ) ≤ n - 1) ha0, mul_nonneg (by linarith : (0:ℝ) ≤ n - 1) hc0]
    exact key
  · refine ⟨srcPN hn G, ⟨G, rfl⟩, ?_⟩
    rw [item4_core hn hbn G hG G]
    have h1 : ∑ i ∈ G, (if i ∈ G then (0:ℝ) else 1) = 0 := Finset.sum_eq_zero (fun i hi => by simp [hi])
    have h2 : ∑ i ∈ G, (if i ∈ G then (1:ℝ) else 0) = G.card := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos hi)]; simp
    rw [h1, h2, ← hGr]
    have : (4 * (n:ℝ) - 2) ≠ 0 := by linarith
    rw [zero_sub, abs_neg, abs_of_pos hhpos]
    have h3 : (2 * ((n:ℝ) * (G.card * 2) - G.card)) ≠ 0 := by nlinarith
    rw [div_eq_div_iff h3 this]
    ring


end SSNonExt.Supplement

open SSNonExt SSNonExt.Supplement

theorem solution (b n : ℕ) (hn : 2 ≤ n) (hbn : n < 2 ^ b) (α : Fin n → V b)
    (hα_inj : Function.Injective α) (hα0 : ∀ j, α j ≠ 0) :
    PerfectlyCorrect 2 (shrN (b := b) α) ∧
      IsPrivate 2 0 (srcClassN (b := b) hn) (shrN α) ∧
      (Fintype.card (Share b) = 2 ^ (b + 1) ∧ Fintype.card (KeyN b n) = (2 * n - 1) * 2 ^ b) ∧
      (∀ P ∈ srcClassN (b := b) hn,
        (∃ (Z : Finset (KeyN b n)) (hZ : Z.Nonempty),
          P = PMF.uniformOfFinset Z hZ ∧ (n - 1) * 2 ^ b ≤ Z.card ∧ Z.card ≤ n * 2 ^ b) ∧
        (haveI := keyN_nonempty (b := b) hn;
          (b : ℝ) + Real.logb 2 ((n : ℝ) - 1) ≤ minEntropy P)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ Ext : KeyN b n → (Fin ℓ → Bool),
        ∃ P ∈ srcClassN (b := b) hn,
          1 / (4 * (n : ℝ) - 2) ≤ TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∃ g : V b → (Fin 1 → Bool),
        (∀ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) ≤ 1 / (4 * (n : ℝ) - 2)) ∧
        (∃ P ∈ srcClassN (b := b) hn,
          TV (P.map (g ∘ keyIndexN)) (PMF.uniformOfFintype (Fin 1 → Bool)) = 1 / (4 * (n : ℝ) - 2))) := by
  refine ⟨corr_N α hα_inj, priv_N hn α hα0, cards_N hn hbn, ?_, ?_, item4_N hn hbn⟩
  · rintro P ⟨T, rfl⟩
    exact item2_N hn hbn T
  · intro ℓ hℓ Ext
    exact item3_N hn hbn ℓ hℓ Ext
