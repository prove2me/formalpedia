-- Prove2me | solution 1 for WaterFillingMinimax.fact_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:45:29.014341+00:00
-- url     : https://prove2.me/submissions/5a77691f-3313-42c7-b1d2-6737299b0b88

import Mathlib
import Definitions.hex_d4.hex_22.Def_WaterFillingMinimax_Model


open Finset RetailVariety.Fashion

namespace WFLib

/-- the first `k` positions -/
abbrev pre (n k : ℕ) : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < k)

lemma card_pre {n k : ℕ} (hk : k ≤ n) : (pre n k).card = k := by
  have := @Fin.card_filter_val_lt n k
  simp only [pre]
  rw [this]; omega

/-- any `k`-subset has sum at most the sum of the first `k` entries of an antitone rearrangement -/
lemma sum_le_top {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (hσ : Antitone (y ∘ σ))
    (T : Finset (Fin n)) : ∑ i ∈ T, y i ≤ ∑ i ∈ pre n T.card, y (σ i) := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp [pre]
  have hkn : T.card ≤ n := by simpa using T.card_le_univ
  set k := T.card with hk
  let a : Fin n := ⟨k - 1, by omega⟩
  set lam := y (σ a) with hlam
  have h1 : ∀ i, y i ≤ lam + max (y i - lam) 0 := fun i => by
    have := le_max_left (y i - lam) 0; linarith
  have h2 : ∑ i ∈ T, y i ≤ ∑ i ∈ T, (lam + max (y i - lam) 0) := sum_le_sum fun i _ => h1 i
  have h3 : ∑ i ∈ T, max (y i - lam) 0 ≤ ∑ i, max (y i - lam) 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => le_max_right _ _
  have h4 : ∑ i, max (y i - lam) 0 = ∑ i, max (y (σ i) - lam) 0 :=
    (Equiv.sum_comp σ (fun i => max (y i - lam) 0)).symm
  have h5 : ∑ i, max (y (σ i) - lam) 0 = ∑ i ∈ pre n k, (y (σ i) - lam) := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
    have e1 : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), max (y (σ i) - lam) 0 = 0 := by
      apply sum_eq_zero
      intro i hi
      simp only [mem_filter, mem_univ, true_and, not_lt] at hi
      have : y (σ i) ≤ lam := hσ (show a ≤ i by simp [a, Fin.le_def]; omega)
      simp [this]
    rw [e1, add_zero]
    apply sum_congr rfl
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have : lam ≤ y (σ i) := hσ (show i ≤ a by simp [a, Fin.le_def]; omega)
    simp [this]
  have h6 : ∑ i ∈ pre n k, (y (σ i) - lam) = ∑ i ∈ pre n k, y (σ i) - k * lam := by
    rw [sum_sub_distrib, sum_const, card_pre hkn]; simp
  have h7 : ∑ i ∈ T, (lam + max (y i - lam) 0) = k * lam + ∑ i ∈ T, max (y i - lam) 0 := by
    rw [sum_add_distrib, sum_const]; simp [hk]
  linarith

/-- an antitone rearrangement exists -/
lemma exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Antitone (x ∘ σ) := by
  refine ⟨Tuple.sort x * Fin.revPerm, ?_⟩
  intro a b hab
  have hm := Tuple.monotone_sort x
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, Fin.revPerm_apply]
  exact hm (Fin.rev_anti hab)

/-- the sorted partial sums do not depend on the antitone rearrangement chosen -/
lemma sorted_sum_eq {n : ℕ} (y : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) (hσ : Antitone (y ∘ σ))
    (hτ : Antitone (y ∘ τ)) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ pre n k, y (σ i) = ∑ i ∈ pre n k, y (τ i) := by
  have hs : ∀ (σ τ : Equiv.Perm (Fin n)), Antitone (y ∘ τ) →
      ∑ i ∈ pre n k, y (σ i) ≤ ∑ i ∈ pre n k, y (τ i) := by
    intro σ τ hτ
    have := sum_le_top y τ hτ ((pre n k).map σ.toEmbedding)
    rw [sum_map, card_map, card_pre hk] at this
    simpa using this
  exact le_antisymm (hs σ τ hτ) (hs τ σ hσ)

/-- Criterion C: majorization from set comparisons on top sets. -/
theorem majorized_of_sets {n : ℕ} {x y : Fin n → ℝ} (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ R : Finset (Fin n), (∀ i ∈ R, ∀ j ∉ R, x j ≤ x i) →
      ∃ T : Finset (Fin n), T.card = R.card ∧ ∑ i ∈ R, x i ≤ ∑ i ∈ T, y i) :
    Majorized x y := by
  obtain ⟨σx, hσx⟩ := exists_antitone_perm x
  obtain ⟨σy, hσy⟩ := exists_antitone_perm y
  refine ⟨σx, σy, hσx, hσy, ?_, ?_⟩
  · rw [Equiv.sum_comp σx x, Equiv.sum_comp σy y, hsum]
  intro k _ hk
  set R := (pre n k).map σx.toEmbedding with hR
  have htop : ∀ i ∈ R, ∀ j ∉ R, x j ≤ x i := by
    intro i hi j hj
    simp only [hR, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    have hb : ¬ (σx.symm j).val < k := fun hb => hj ⟨σx.symm j, hb, by simp⟩
    have : x (σx (σx.symm j)) ≤ x (σx a) := hσx (show a ≤ σx.symm j by
      rw [Fin.le_def]; omega)
    simpa using this
  obtain ⟨T, hT, hle⟩ := h R htop
  have hRc : R.card = k := by rw [hR, card_map, card_pre hk.le]
  have e1 : ∑ i ∈ R, x i = ∑ i ∈ pre n k, x (σx i) := by rw [hR, sum_map]; rfl
  have := sum_le_top y σy hσy T
  rw [hT, hRc] at this
  rw [← e1]; linarith

/-- The `λ`-criterion. -/
theorem majorized_of_min {n : ℕ} {x y : Fin n → ℝ} (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ lam : ℝ, ∑ i, min (y i) lam ≤ ∑ i, min (x i) lam) : Majorized x y := by
  obtain ⟨σy, hσy⟩ := exists_antitone_perm y
  apply majorized_of_sets hsum
  intro R _
  have hkn : R.card ≤ n := by simpa using R.card_le_univ
  set k := R.card with hk
  set T := (pre n k).map σy.toEmbedding with hT
  have hTc : T.card = k := by rw [hT, card_map, card_pre hkn]
  refine ⟨T, hTc, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0.symm.symm, Finset.card_eq_zero.mp (hTc.trans h0)]
    simp
  let a : Fin n := ⟨k - 1, by omega⟩
  set lam := y (σy a)
  have hmemT : ∀ i, i ∈ T ↔ (σy.symm i).val < k := by
    intro i
    simp only [hT, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hi; exact ⟨σy.symm i, hi, by simp⟩
  have hy1 : ∑ i, min (y i) lam = ∑ i ∈ univ \ T, y i + k * lam := by
    rw [← sum_sdiff (subset_univ T)]
    have eT : ∑ i ∈ T, min (y i) lam = k * lam := by
      rw [sum_congr rfl (g := fun _ => lam), sum_const, hTc]
      · simp
      intro i hi
      rw [hmemT] at hi
      have : lam ≤ y (σy (σy.symm i)) := hσy (show σy.symm i ≤ a by rw [Fin.le_def]; simp [a]; omega)
      simp at this; exact min_eq_right this
    have eTc : ∑ i ∈ univ \ T, min (y i) lam = ∑ i ∈ univ \ T, y i := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_sdiff, mem_univ, true_and] at hi
      rw [hmemT] at hi
      have : y (σy (σy.symm i)) ≤ lam := hσy (show a ≤ σy.symm i by rw [Fin.le_def]; simp [a]; omega)
      simp at this; exact min_eq_left this
    rw [eT, eTc]
  have hx1 : ∑ i, min (x i) lam ≤ ∑ i ∈ univ \ R, x i + k * lam := by
    rw [← sum_sdiff (subset_univ R)]
    have eR : ∑ i ∈ R, min (x i) lam ≤ k * lam := by
      calc ∑ i ∈ R, min (x i) lam ≤ ∑ i ∈ R, lam := sum_le_sum fun i _ => min_le_right _ _
        _ = k * lam := by simp [hk]
    have eRc : ∑ i ∈ univ \ R, min (x i) lam ≤ ∑ i ∈ univ \ R, x i :=
      sum_le_sum fun i _ => min_le_left _ _
    linarith
  have hx2 := sum_sdiff (subset_univ R) (f := x)
  have hy2 := sum_sdiff (subset_univ T) (f := y)
  linarith [h lam]

/-- top-`k` sum characterization: from a majorization, compare set sums with sorted sums -/
lemma maj_sum_eq {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) : ∑ i, x i = ∑ i, y i := by
  obtain ⟨σx, σy, -, -, hs, -⟩ := h
  rwa [Equiv.sum_comp σx x, Equiv.sum_comp σy y] at hs

lemma maj_pre_le {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) (σx σy : Equiv.Perm (Fin n))
    (hx : Antitone (x ∘ σx)) (hy : Antitone (y ∘ σy)) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ pre n k, x (σx i) ≤ ∑ i ∈ pre n k, y (σy i) := by
  obtain ⟨σx', σy', hx', hy', hs, hle⟩ := h
  rw [sorted_sum_eq x σx σx' hx hx' k hk, sorted_sum_eq y σy σy' hy hy' k hk]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp [pre]
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact hle k hpos hlt
  · subst heq
    have e1 : pre k k = univ := by ext i; simp [pre]
    rw [e1]; exact hs.le

theorem majorized_trans {n : ℕ} {x y z : Fin n → ℝ} (h1 : Majorized x y) (h2 : Majorized y z) :
    Majorized x z := by
  obtain ⟨σx, hx⟩ := exists_antitone_perm x
  obtain ⟨σy, hy⟩ := exists_antitone_perm y
  obtain ⟨σz, hz⟩ := exists_antitone_perm z
  refine ⟨σx, σz, hx, hz, ?_, ?_⟩
  · rw [Equiv.sum_comp σx x, Equiv.sum_comp σz z, maj_sum_eq h1, maj_sum_eq h2]
  intro k _ hk
  exact (maj_pre_le h1 σx σy hx hy k hk.le).trans (maj_pre_le h2 σy σz hy hz k hk.le)

theorem majorized_refl {n : ℕ} (x : Fin n → ℝ) : Majorized x x := by
  obtain ⟨σ, hσ⟩ := exists_antitone_perm x
  exact ⟨σ, σ, hσ, hσ, rfl, fun _ _ _ => le_rfl⟩

lemma majorized_comp_left {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) (h : Majorized x y) :
    Majorized (x ∘ ρ) y := by
  obtain ⟨σx, σy, hx, hy, hs, hle⟩ := h
  refine ⟨ρ⁻¹ * σx, σy, ?_, hy, ?_, ?_⟩
  · have : (x ∘ ρ) ∘ ⇑(ρ⁻¹ * σx) = x ∘ σx := by
      funext i; simp [Equiv.Perm.coe_mul]
    rw [this]; exact hx
  · simpa [Equiv.Perm.coe_mul] using hs
  · intro k h1 h2; simpa [Equiv.Perm.coe_mul] using hle k h1 h2

lemma majorized_comp_right {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) (h : Majorized x y) :
    Majorized x (y ∘ ρ) := by
  obtain ⟨σx, σy, hx, hy, hs, hle⟩ := h
  refine ⟨σx, ρ⁻¹ * σy, hx, ?_, ?_, ?_⟩
  · have : (y ∘ ρ) ∘ ⇑(ρ⁻¹ * σy) = y ∘ σy := by
      funext i; simp [Equiv.Perm.coe_mul]
    rw [this]; exact hy
  · simpa [Equiv.Perm.coe_mul] using hs
  · intro k h1 h2; simpa [Equiv.Perm.coe_mul] using hle k h1 h2

lemma majorized_comp_left_iff {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) :
    Majorized (x ∘ ρ) y ↔ Majorized x y := by
  constructor
  · intro h
    have := majorized_comp_left ρ⁻¹ h
    have e : (x ∘ ρ) ∘ ⇑ρ⁻¹ = x := by funext i; simp
    rwa [e] at this
  · exact majorized_comp_left ρ

lemma majorized_comp_right_iff {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) :
    Majorized x (y ∘ ρ) ↔ Majorized x y := by
  constructor
  · intro h
    have := majorized_comp_right ρ⁻¹ h
    have e : (y ∘ ρ) ∘ ⇑ρ⁻¹ = y := by funext i; simp
    rwa [e] at this
  · exact majorized_comp_right ρ

end WFLib


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace F2

lemma feasible_le {n : ℕ} {N : Finset (Fin n)} {q : ℝ} {x : Fin n → ℝ} (hx : x ∈ feasibleSet N q)
    (i : Fin n) : x i ≤ q := by
  obtain ⟨h0, -, hs⟩ := hx
  rw [← hs]
  exact single_le_sum (f := x) (fun j _ => h0 j) (mem_univ i)

lemma allocSet_closed {n m : ℕ} (E : Fin m → Request n) :
    IsClosed {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} := by
  have e : {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} =
      (⋂ t, ⋂ i, {x : Fin m → Fin n → ℝ | 0 ≤ x t i}) ∩
      (⋂ t, ⋂ i, {x : Fin m → Fin n → ℝ | i ∉ (E t).N → x t i = 0}) ∩
      (⋂ t, {x : Fin m → Fin n → ℝ | ∑ i, x t i = (E t).q}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, FeasibleAlloc, feasibleSet,
      Nonneg]
    constructor
    · intro h; exact ⟨⟨fun t => (h t).1, fun t => (h t).2.1⟩, fun t => (h t).2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ t; exact ⟨h1 t, h2 t, h3 t⟩
  rw [e]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · refine isClosed_iInter fun t => isClosed_iInter fun i => ?_
    by_cases hi : i ∈ (E t).N
    · simp [hi]
    · simp only [hi, not_false_eq_true, forall_const]
      exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const

lemma allocSet_compact {n m : ℕ} (E : Fin m → Request n) :
    IsCompact {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} := by
  have hK : IsCompact (Set.pi Set.univ fun t : Fin m => Set.pi Set.univ fun _ : Fin n =>
      Set.Icc (0 : ℝ) (E t).q) :=
    isCompact_univ_pi fun t => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (allocSet_closed E) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro t i
  exact ⟨(hx t).1 i, feasible_le (hx t) i⟩

lemma allocSet_nonempty {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    {x : Fin m → Fin n → ℝ | FeasibleAlloc E x}.Nonempty := by
  classical
  refine ⟨fun t i => if i = (hE t).1.choose then (E t).q else 0, ?_⟩
  intro t
  refine ⟨?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> simp [(hE t).2]
  · intro i hi; dsimp only
    rw [if_neg]; intro h; exact hi (h ▸ (hE t).1.choose_spec)
  · simp

/-- the sum-of-squares potential -/
noncomputable def phi {n m : ℕ} (x : Fin m → Fin n → ℝ) : ℝ := ∑ i, (∑ t, x t i) ^ 2

lemma phi_continuous {n m : ℕ} : Continuous (phi : (Fin m → Fin n → ℝ) → ℝ) := by
  unfold phi; fun_prop

/-- exchange property of a minimizer -/
lemma exchange {n m : ℕ} (E : Fin m → Request n) (x : Fin m → Fin n → ℝ) (hx : FeasibleAlloc E x)
    (hmin : ∀ y, FeasibleAlloc E y → phi x ≤ phi y) (t : Fin m) (i j : Fin n)
    (hj : 0 < x t j) (hi : i ∈ (E t).N) : ∑ s, x s j ≤ ∑ s, x s i := by
  classical
  by_contra hlt
  push Not at hlt
  set ℓ : Fin n → ℝ := fun k => ∑ s, x s k with hℓ
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hjN : j ∈ (E t).N := by
    by_contra h; rw [(hx t).2.1 j h] at hj; exact lt_irrefl _ hj
  set D := ℓ j - ℓ i with hD
  have hDpos : 0 < D := by simp only [hD, hℓ]; linarith
  set ε := min (x t j) (D / 2) with hε
  have hεpos : 0 < ε := lt_min hj (by linarith)
  have hε1 : ε ≤ x t j := min_le_left _ _
  have hε2 : ε ≤ D / 2 := min_le_right _ _
  set d : Fin n → ℝ := fun k => (if k = i then ε else 0) - (if k = j then ε else 0) with hd
  set y : Fin m → Fin n → ℝ := fun s k => x s k + if s = t then d k else 0 with hy
  have hyF : FeasibleAlloc E y := by
    intro s
    by_cases hst : s = t
    · subst hst
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [hy, hd, if_true]
        by_cases hki : k = i
        · subst hki; simp [hij]; have := (hx s).1 k; linarith
        · by_cases hkj : k = j
          · subst hkj; simp [hki]; linarith
          · simp [hki, hkj]; exact (hx s).1 k
      · intro k hk
        have hki : k ≠ i := by rintro rfl; exact hk hi
        have hkj : k ≠ j := by rintro rfl; exact hk hjN
        simp [hy, hd, hki, hkj, (hx s).2.1 k hk]
      · simp only [hy, hd, if_true, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ]
        rw [(hx s).2.2]; ring
    · have : y s = x s := by funext k; simp [hy, hst]
      rw [this]; exact hx s
  have hly : ∀ k, ∑ s, y s k = ℓ k + d k := by
    intro k; simp [hy, sum_add_distrib, hℓ]
  have hphi : phi y = phi x + 2 * ε * (ℓ i - ℓ j) + 2 * ε ^ 2 := by
    unfold phi
    simp_rw [hly]
    have e1 : ∀ k, (ℓ k + d k) ^ 2 = ℓ k ^ 2 + (2 * ℓ k * d k + d k ^ 2) := fun k => by ring
    simp_rw [e1]
    rw [sum_add_distrib, sum_add_distrib]
    have e2 : ∑ k, 2 * ℓ k * d k = 2 * ε * (ℓ i - ℓ j) := by
      simp only [hd, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      ring
    have e3 : ∑ k, d k ^ 2 = 2 * ε ^ 2 := by
      have : ∀ k, d k ^ 2 = (if k = i then ε ^ 2 else 0) + (if k = j then ε ^ 2 else 0) := by
        intro k
        simp only [hd]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      simp_rw [this]
      rw [sum_add_distrib]; simp; ring
    rw [e2, e3]
    have : (fun k => (∑ s, x s k)) = ℓ := rfl
    simp only [hℓ]; ring
  have := hmin y hyF
  rw [hphi] at this
  have : ε * D ≤ 0 := by nlinarith
  nlinarith

theorem exists_isOPT_min {n m : ℕ} (E : Fin m → Request n)
    (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    ∃ ℓ, IsOPT E ℓ ∧ ∀ y, FeasibleAlloc E y → ∑ i, ℓ i ^ 2 ≤ phi y := by
  classical
  obtain ⟨x, hx, hmin⟩ := (allocSet_compact E).exists_isMinOn (allocSet_nonempty E hE)
    phi_continuous.continuousOn
  have hmin' : ∀ y, FeasibleAlloc E y → phi x ≤ phi y := fun y hy => hmin hy
  have hx' : FeasibleAlloc E x := hx
  refine ⟨∑ t, x t, ⟨⟨x, hx', rfl⟩, ?_⟩, ?_⟩
  rotate_left
  · intro y hy
    have := hmin' y hy
    simpa [phi, Finset.sum_apply] using this
  rintro ℓ' ⟨y, hy, rfl⟩
  have happ : ∀ (z : Fin m → Fin n → ℝ) (k : Fin n), (∑ t, z t) k = ∑ t, z t k := by
    intro z k; simp [Finset.sum_apply]
  have htot : ∀ z : Fin m → Fin n → ℝ, FeasibleAlloc E z → ∑ k, (∑ t, z t) k = ∑ t, (E t).q := by
    intro z hz
    simp_rw [happ]; rw [sum_comm]
    exact sum_congr rfl fun t _ => (hz t).2.2
  apply WFLib.majorized_of_min (by rw [htot x hx', htot y hy])
  intro lam
  simp_rw [happ]
  set ℓ : Fin n → ℝ := fun k => ∑ t, x t k with hℓ
  set L := univ.filter (fun k : Fin n => ℓ k < lam) with hL
  -- bound for ℓ'
  have h1 : ∑ k, min (∑ t, y t k) lam ≤ ∑ k ∈ L, ∑ t, y t k + ∑ k ∈ univ \ L, lam := by
    rw [← sum_sdiff (subset_univ L), add_comm]
    exact add_le_add (sum_le_sum fun k _ => min_le_left _ _) (sum_le_sum fun k _ => min_le_right _ _)
  have h2 : ∑ k, min (ℓ k) lam = ∑ k ∈ L, ℓ k + ∑ k ∈ univ \ L, lam := by
    rw [← sum_sdiff (subset_univ L), add_comm]
    congr 1
    · exact sum_congr rfl fun k hk => by
        simp only [hL, mem_filter, mem_univ, true_and] at hk; exact min_eq_left hk.le
    · exact sum_congr rfl fun k hk => by
        simp only [hL, mem_sdiff, mem_univ, mem_filter, true_and, not_lt] at hk; exact min_eq_right hk
  have h3 : ∑ k ∈ L, ∑ t, y t k ≤ ∑ k ∈ L, ℓ k := by
    simp only [hℓ]
    rw [sum_comm, sum_comm (s := L)]
    apply sum_le_sum
    intro t _
    by_cases hc : ∃ i ∈ (E t).N, i ∈ L
    · obtain ⟨i, hiN, hiL⟩ := hc
      have hxL : ∑ k ∈ L, x t k = (E t).q := by
        rw [← (hx' t).2.2, ← sum_sdiff (subset_univ L)]
        have : ∑ k ∈ univ \ L, x t k = 0 := by
          apply sum_eq_zero
          intro k hk
          rcases ((hx' t).1 k).lt_or_eq with hp | hz
          · exfalso
            have := exchange E x hx' hmin' t i k hp hiN
            simp only [hL, mem_sdiff, mem_univ, mem_filter, true_and, not_lt] at hk
            simp only [hL, mem_filter, mem_univ, true_and] at hiL
            simp only [hℓ] at hk hiL
            linarith
          · exact hz.symm
        rw [this, zero_add]
      rw [hxL, ← (hy t).2.2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ L) fun k _ _ => (hy t).1 k
    · push Not at hc
      have : ∑ k ∈ L, y t k = 0 := by
        apply sum_eq_zero; intro k hk
        exact (hy t).2.1 k (fun hkN => hc k hkN hk)
      rw [this]
      exact sum_nonneg fun k _ => (hx' t).1 k
  have : (fun k => ∑ t, x t k) = ℓ := rfl
  rw [show (∑ k, min (∑ t, x t k) lam) = ∑ k, min (ℓ k) lam from rfl, h2]
  linarith

theorem exists_isOPT {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    ∃ ℓ, IsOPT E ℓ :=
  (exists_isOPT_min E hE).imp fun _ h => h.1

end F2
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace CM

lemma isOPT_OPT {n m : ℕ} (E : Fin m → Request n) (h : ∃ ℓ, IsOPT E ℓ) : IsOPT E (OPT E) := by
  unfold OPT; rw [dif_pos h]; exact Classical.choose_spec h

lemma loadSet_apply {n m : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin n) : (∑ t, x t) k = ∑ t, x t k := by
  simp [Finset.sum_apply]

lemma loadSet_nonneg {n m : ℕ} {E : Fin m → Request n} {ℓ : Fin n → ℝ} (h : ℓ ∈ loadSet E)
    (i : Fin n) : 0 ≤ ℓ i := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [loadSet_apply]; exact sum_nonneg fun t _ => (hx t).1 i

lemma loadSet_sum {n m : ℕ} {E : Fin m → Request n} {ℓ : Fin n → ℝ} (h : ℓ ∈ loadSet E) :
    ∑ i, ℓ i = ∑ t, (E t).q := by
  obtain ⟨x, hx, rfl⟩ := h
  simp_rw [loadSet_apply]; rw [sum_comm]
  exact sum_congr rfl fun t _ => (hx t).2.2

/-- sum of a set of loads is bounded by the supply of the online nodes touching it -/
lemma loadSet_set_le {n m : ℕ} {E : Fin m → Request n} {x : Fin m → Fin n → ℝ}
    (hx : FeasibleAlloc E x) (B : Finset (Fin n)) (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ t, ¬ P t → ∀ i ∈ B, i ∉ (E t).N) :
    ∑ i ∈ B, (∑ t, x t) i ≤ ∑ t ∈ univ.filter P, (E t).q := by
  simp_rw [loadSet_apply]
  rw [sum_comm, ← sum_filter_add_sum_filter_not univ P]
  have h0 : ∑ t ∈ univ.filter (fun t => ¬ P t), ∑ i ∈ B, x t i = 0 := by
    apply sum_eq_zero; intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    exact sum_eq_zero fun i hi => (hx t).2.1 i (hP t ht i hi)
  rw [h0, add_zero]
  apply sum_le_sum; intro t _
  rw [← (hx t).2.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => (hx t).1 i

/-- the minimum of a majorized vector is at least the minimum of the majorizing one -/
lemma maj_min {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) (c : ℝ) (hy : ∀ j, c ≤ y j) :
    ∀ i, c ≤ x i := by
  intro i
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact i.elim0)
  obtain ⟨σx, hσx⟩ := WFLib.exists_antitone_perm x
  obtain ⟨σy, hσy⟩ := WFLib.exists_antitone_perm y
  have h1 := WFLib.maj_pre_le h σx σy hσx hσy (n - 1) (by omega)
  have hs := WFLib.maj_sum_eq h
  let a : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∀ z : Fin n → ℝ, ∀ σ : Equiv.Perm (Fin n),
      ∑ j, z j = ∑ j ∈ WFLib.pre n (n - 1), z (σ j) + z (σ a) := by
    intro z σ
    rw [← Equiv.sum_comp σ z]
    have : (univ : Finset (Fin n)) = insert a (WFLib.pre n (n - 1)) := by
      ext j; simp [WFLib.pre, a, Fin.ext_iff]; omega
    rw [this, sum_insert (by simp [WFLib.pre, a]), add_comm]
  have e1 := hsplit x σx
  have e2 := hsplit y σy
  have hxa : x (σx a) ≤ x i := by
    have := hσx (show σx.symm i ≤ a by rw [Fin.le_def]; simp [a]; omega)
    simpa using this
  have := hy (σy a)
  linarith

/-- sum of the `j` smallest entries is at most the sum over any `j`-set -/
lemma sum_sort_le {n : ℕ} (x : Fin n → ℝ) (B : Finset (Fin n)) :
    ∑ i ∈ WFLib.pre n B.card, x (Tuple.sort x i) ≤ ∑ i ∈ B, x i := by
  have hm := Tuple.monotone_sort x
  have ha : Antitone ((fun i => -x i) ∘ Tuple.sort x) := fun a b hab => by
    simp only [Function.comp_apply, neg_le_neg_iff]; exact hm hab
  have := WFLib.sum_le_top (fun i => -x i) (Tuple.sort x) ha B
  simp only [sum_neg_distrib, neg_le_neg_iff] at this
  exact this

/-- comparison of threshold sums -/
lemma threshold_le {ι κ : Type} [Fintype ι] [Fintype κ] (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hg : Monotone g) (N : ℕ) (p : ι → ℝ) (d : ι → ℕ) (q : κ → ℝ) (c : κ → ℕ)
    (hp : ∀ t, 0 ≤ p t) (hd : ∀ t, d t ≤ N) (hc : ∀ s, c s ≤ N)
    (h : ∀ r, ∑ t ∈ univ.filter (fun t => r < d t), p t ≤ ∑ s ∈ univ.filter (fun s => r < c s), q s) :
    ∑ t, p t * g (d t) ≤ ∑ s, q s * g (c s) := by
  set δ : ℕ → ℝ := fun r => g (r + 1) - g r
  have hδ : ∀ r, 0 ≤ δ r := fun r => by simp only [δ]; linarith [hg (Nat.le_succ r)]
  have hrep : ∀ a, a ≤ N → g a = ∑ r ∈ range (N + 1), if r < a then δ r else 0 := by
    intro a ha
    rw [← sum_filter]
    have : (range (N + 1)).filter (fun r => r < a) = range a := by
      ext r; simp; omega
    rw [this, sum_range_sub (fun r => g r) a, hg0, sub_zero]
  have e1 : ∀ (α : Type) [Fintype α] (w : α → ℝ) (e : α → ℕ), (∀ a, e a ≤ N) →
      ∑ t, w t * g (e t) = ∑ r ∈ range (N + 1), δ r * ∑ t ∈ univ.filter (fun t => r < e t), w t := by
    intro α _ w e he
    simp_rw [fun t => hrep (e t) (he t), mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [sum_filter]
    apply sum_congr rfl; intro t _
    split_ifs <;> ring
  rw [e1 ι p d hd, e1 κ q c hc]
  apply sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_left (h r) (hδ r)

end CM
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace F2F

lemma majEquiv_sq {n : ℕ} {x y : Fin n → ℝ} (h : MajEquiv x y) : ∑ i, x i ^ 2 = ∑ i, y i ^ 2 := by
  obtain ⟨σx, hx⟩ := WFLib.exists_antitone_perm x
  obtain ⟨σy, hy⟩ := WFLib.exists_antitone_perm y
  have hS : ∀ k, k ≤ n → ∑ i ∈ WFLib.pre n k, x (σx i) = ∑ i ∈ WFLib.pre n k, y (σy i) := by
    intro k hk
    exact le_antisymm (WFLib.maj_pre_le h.1 σx σy hx hy k hk) (WFLib.maj_pre_le h.2 σy σx hy hx k hk)
  have hpt : ∀ j : Fin n, x (σx j) = y (σy j) := by
    intro j
    have e : WFLib.pre n (j.val + 1) = insert j (WFLib.pre n j.val) := by
      ext i; simp [WFLib.pre, Fin.ext_iff]; omega
    have h1 := hS (j.val + 1) j.isLt
    have h2 := hS j.val j.isLt.le
    rw [e, sum_insert (by simp [WFLib.pre]), sum_insert (by simp [WFLib.pre])] at h1
    linarith
  rw [← Equiv.sum_comp σx (fun i => x i ^ 2), ← Equiv.sum_comp σy (fun i => y i ^ 2)]
  exact sum_congr rfl fun j _ => by rw [hpt j]

lemma loadSet_mid {n m : ℕ} {E : Fin m → Request n} {a b : Fin n → ℝ} (ha : a ∈ loadSet E)
    (hb : b ∈ loadSet E) : (fun i => (a i + b i) / 2) ∈ loadSet E := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine ⟨fun t i => (x t i + y t i) / 2, ?_, ?_⟩
  · intro t
    refine ⟨fun i => by have := (hx t).1 i; have := (hy t).1 i; dsimp only; linarith, ?_, ?_⟩
    · intro i hi; simp [(hx t).2.1 i hi, (hy t).2.1 i hi]
    · rw [← sum_div, sum_add_distrib, (hx t).2.2, (hy t).2.2]; ring
  · funext i; simp only [Finset.sum_apply]; rw [← sum_div, sum_add_distrib]

lemma sq_le_of_mem {n m : ℕ} {E : Fin m → Request n} {ℓ : Fin n → ℝ}
    (hmin : ∀ y, FeasibleAlloc E y → ∑ i, ℓ i ^ 2 ≤ F2.phi y) {ℓ' : Fin n → ℝ}
    (h : ℓ' ∈ loadSet E) : ∑ i, ℓ i ^ 2 ≤ ∑ i, ℓ' i ^ 2 := by
  obtain ⟨y, hy, rfl⟩ := h
  have := hmin y hy
  simpa [F2.phi, Finset.sum_apply] using this

theorem fact_2 {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    (∃! ℓ, IsOPT E ℓ) ∧ IsOPT E (OPT E) ∧
    (∀ f : (Fin n → ℝ) → ℝ, SchurConcaveOn f → ∀ ℓ ∈ loadSet E, f ℓ ≤ f (OPT E)) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SchurConvexOn g → ∀ ℓ ∈ loadSet E, g (OPT E) ≤ g ℓ) := by
  obtain ⟨ls, hls, hmin⟩ := F2.exists_isOPT_min E hE
  have hopt : IsOPT E (OPT E) := CM.isOPT_OPT E ⟨ls, hls⟩
  refine ⟨⟨ls, hls, ?_⟩, hopt, ?_, ?_⟩
  · intro ℓ hℓ
    have heq : ∑ i, ℓ i ^ 2 = ∑ i, ls i ^ 2 := majEquiv_sq ⟨hℓ.2 ls hls.1, hls.2 ℓ hℓ.1⟩
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, ℓ j ≠ ls j := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hmid := sq_le_of_mem hmin (loadSet_mid hℓ.1 hls.1)
    have hpos : 0 < ∑ i, (ℓ i - ls i) ^ 2 := by
      apply lt_of_lt_of_le (b := (ℓ j - ls j) ^ 2)
      · exact pow_pos (abs_pos.mpr (sub_ne_zero.mpr hj)) 2 |>.trans_eq (sq_abs _)
      · exact single_le_sum (f := fun i => (ℓ i - ls i) ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
    have e : ∑ i, ((ℓ i + ls i) / 2) ^ 2 =
        (∑ i, ℓ i ^ 2 + ∑ i, ls i ^ 2) / 2 - (∑ i, (ℓ i - ls i) ^ 2) / 4 := by
      rw [← sum_add_distrib, sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, heq] at hmid
    linarith
  · intro f hf ℓ hℓ
    exact hf _ _ (fun i => CM.loadSet_nonneg hopt.1 i) (fun i => CM.loadSet_nonneg hℓ i) (hopt.2 ℓ hℓ)
  · intro g hg ℓ hℓ
    exact hg _ _ (fun i => CM.loadSet_nonneg hopt.1 i) (fun i => CM.loadSet_nonneg hℓ i) (hopt.2 ℓ hℓ)

end F2F
end WaterFillingMinimax


open Finset RetailVariety.Fashion WaterFillingMinimax

theorem solution {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    (∃! ℓ, IsOPT E ℓ) ∧ IsOPT E (OPT E) ∧
    (∀ f : (Fin n → ℝ) → ℝ, SchurConcaveOn f → ∀ ℓ ∈ loadSet E, f ℓ ≤ f (OPT E)) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SchurConvexOn g → ∀ ℓ ∈ loadSet E, g (OPT E) ≤ g ℓ) :=
  WaterFillingMinimax.F2F.fact_2 E hE
