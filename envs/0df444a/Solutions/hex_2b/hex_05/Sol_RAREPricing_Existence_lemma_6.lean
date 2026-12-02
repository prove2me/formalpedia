-- Prove2me | solution 1 for RAREPricing.Existence.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:37.815948+00:00
-- url     : https://prove2.me/submissions/7a62540c-c7c5-426f-a0ef-544b3a4eb79e

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_90.hex_47.Thm_RAREPricing_Existence_lemma_11

section
namespace RAREPricing.Dev.Basic

open RAREPricing.Existence

variable {n m : ℕ}


theorem bump_apply (z : Fin m → ℝ) (j : Fin m) (ε : ℝ) (k : Fin m) :
    (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k = z k + if k = j then ε else 0 := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem sum_update_apply (x : Fin n → Fin m → ℝ) (i : Fin n) (y : Fin m → ℝ) (k : Fin m) :
    ∑ l, Function.update x i y l k = ∑ l, x l k - x i k + y k := by
  have : ∀ l, Function.update x i y l k = x l k + (if l = i then y k - x i k else 0) := by
    intro l
    by_cases h : l = i
    · subst h; simp
    · simp [h, Function.update_of_ne h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Replacing one buyer's bundle by a strictly better affordable one contradicts demand. -/
theorem dem_no_improve (M : Market n m) (s : Setting) (p : Fin m → ℝ) (hp : 0 ≤ p)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ Dem M s p) (i : Fin n) (y : Fin m → ℝ) (hy : y ∈ cube m)
    (hcost : ∑ k, p k * y k ≤ M.b i)
    (hstock : s = Setting.rivalrous → ∀ k, ∑ l, x l k - x i k + y k ≤ 1) :
    ¬ M.u i (x i) < M.u i y := by
  intro hlt
  cases s with
  | nonrivalrous =>
    have h := hx i
    exact absurd (h.2 y ⟨hy, hcost⟩) (not_le.2 hlt)
  | rivalrous =>
    have hs := hstock rfl
    obtain ⟨⟨hc, hst, hb⟩, hpo⟩ := hx
    apply hpo (Function.update x i y)
    · refine ⟨?_, ?_, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hy
        · simpa [Function.update_of_ne h] using hc l
      · intro k
        rw [sum_update_apply]; exact hs k
      · intro l
        by_cases h : l = i
        · subst h; simpa using hcost
        · simpa [Function.update_of_ne h] using hb l
    · refine ⟨?_, i, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hlt.le
        · simp [Function.update_of_ne h]
      · simpa using hlt

theorem dem_cube (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (i : Fin n) : x i ∈ cube m := by
  cases s with
  | rivalrous => exact hx.1.1 i
  | nonrivalrous => exact (hx i).1.1

theorem dem_budget (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (i : Fin n) : ∑ k, p k * x i k ≤ M.b i := by
  cases s with
  | rivalrous => exact hx.1.2.2 i
  | nonrivalrous => exact (hx i).1.2

theorem dem_stock (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (hs : s = Setting.rivalrous) (k : Fin m) : ∑ l, x l k ≤ 1 := by
  subst hs; exact hx.1.2.1 k

theorem one_le_nu (M : Market n m) (s : Setting) : 1 ≤ nu M s := by
  cases s with
  | rivalrous => simp [nu]
  | nonrivalrous =>
    simp only [nu]
    exact_mod_cast M.one_le_n

end RAREPricing.Dev.Basic
end

section
namespace RAREPricing.Existence

theorem chk_lemma_6 {n m : ℕ} (M : Market n m) (s : Setting) (j : Fin m) (ρj σj : ℝ)
    (hsec : IsSecurityPair M s j ρj σj) :
    ∃ Lj : ℝ, IsOverpricingBound M s j ρj σj Lj := by
  obtain ⟨hρ, -, -⟩ := hsec
  set B : ℝ := M.totalBudget with hB
  have hn : (0 : ℝ) < n := by exact_mod_cast M.one_le_n
  have hBpos : 0 < B := by
    apply Finset.sum_pos (fun i _ => M.b_pos i)
    exact ⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩
  have hbmin : 0 < M.bmin := by
    unfold Market.bmin
    exact (Finset.lt_inf'_iff _).2 (fun i _ => M.b_pos i)
  have hnu := RAREPricing.Dev.Basic.one_le_nu M s
  have hβ : 0 < beta M s := by
    cases s with
    | rivalrous => exact hBpos
    | nonrivalrous => exact hbmin
  have hκ : 0 < kappa M s := by
    unfold kappa
    exact div_pos hBpos (mul_pos (by linarith) hβ)
  set a : ℝ := ρj / (2 * kappa M s) with ha
  have hapos : 0 < a := by positivity
  set η : ℝ := min (1 / 2) (a / (2 * n * B)) with hη
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηa : 2 * η * B * n ≤ a := by
    have h : η ≤ a / (2 * n * B) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n * B)).1 h
    nlinarith
  have hex : ∀ p : Fin n × Fin m, ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ cube m, ∀ y ∈ cube m,
      z p.2 ≤ 1 - η → ‖y - (z + η • (Pi.single p.2 (1 : ℝ) : Fin m → ℝ))‖ < δ →
        (fun (_ : ℝ) => M.u p.1) ε z < (fun (_ : ℝ) => M.u p.1) ε y := by
    intro p
    exact RAREPricing.Existence.lemma_11 (fun (_ : ℝ) => M.u p.1)
      ((M.u_continuousOn p.1).comp continuousOn_snd (fun q hq => hq.2))
      (fun _ _ => M.u_strictMonoOn p.1) p.2 η ⟨hηpos, by linarith⟩
  choose δf hδf hδP using hex
  have hne : (Finset.univ : Finset (Fin n × Fin m)).Nonempty :=
    ⟨(⟨0, M.one_le_n⟩, ⟨0, by have := M.two_le_m; omega⟩), Finset.mem_univ _⟩
  set δ : ℝ := Finset.univ.inf' hne δf with hδ
  have hδpos : 0 < δ := (Finset.lt_inf'_iff _).2 (fun p _ => hδf p)
  have hδle : ∀ p, δ ≤ δf p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  refine ⟨max (max B σj) (B / δ), le_max_left _ _, ?_⟩
  intro q hq x hx hLq hothers ⟨k, hkj, hkB⟩
  by_contra hcon
  push Not at hcon
  have hqjB : B < q j := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hLq
  have hqjδ : B / δ < q j := lt_of_le_of_lt (le_max_right _ _) hLq
  have hqjpos : 0 < q j := by linarith
  have hBδ : B < q j * δ := by
    have := (div_lt_iff₀ hδpos).1 hqjδ
    exact this
  have hxnn : ∀ i m', 0 ≤ x i m' := fun i m' =>
    (RAREPricing.Dev.Basic.dem_cube M s q x hx i).1 m'
  have hrev : revenue q x j = q j * ∑ i, x i j := rfl
  -- a buyer with large spending on j
  have hbuyer : ∃ i, a / n < q j * x i j := by
    by_contra h
    push Not at h
    have h1 : ∑ i, q j * x i j ≤ ∑ _i : Fin n, a / n := Finset.sum_le_sum fun i _ => h i
    have h2 : ∑ _i : Fin n, a / n = a := by
      simp; field_simp
    rw [← Finset.mul_sum] at h1
    have : revenue q x j ≤ a := by rw [hrev]; linarith
    linarith
  obtain ⟨i, hi⟩ := hbuyer
  have hbud := RAREPricing.Dev.Basic.dem_budget M s q x hx i
  have hxc := RAREPricing.Dev.Basic.dem_cube M s q x hx i
  have hbiB : M.b i ≤ B :=
    Finset.single_le_sum (f := M.b) (fun l _ => (M.b_pos l).le) (Finset.mem_univ i)
  -- two terms of the cost
  have hpair : q k * x i k + q j * x i j ≤ M.b i := by
    refine le_trans ?_ hbud
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m' => q m' * x i m') (Finset.subset_univ {j, k})
      (fun m' _ _ => mul_nonneg (hq m') (hxnn i m'))
    rw [Finset.sum_pair (Ne.symm hkj)] at this
    linarith
  have hqk : q k = B := hkB
  have hxij0 := hxnn i j
  have hxik0 := hxnn i k
  have hqjxij : q j * x i j ≤ M.b i := by nlinarith [mul_nonneg (hq k) hxik0]
  have hxijδ : x i j < δ := by
    have : q j * x i j < q j * δ := by linarith
    exact lt_of_mul_lt_mul_left this hqjpos.le
  have h2ηB : 2 * η * B ≤ a / n := by
    rw [le_div_iff₀ hn]; linarith
  -- room for the extra units of good k
  have hroom : x i k ≤ 1 - η ∧ (s = Setting.rivalrous → ∑ l, x l k + η ≤ 1) := by
    cases s with
    | nonrivalrous =>
      refine ⟨?_, fun h => by cases h⟩
      have h1 : B * x i k < B - 2 * η * B := by
        rw [hqk] at hpair
        linarith
      have h2 : x i k < 1 - 2 * η := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    | rivalrous =>
      have hS : B * ∑ l, x l k + revenue q x j ≤ B := by
        have h1 : ∑ l, (q k * x l k + q j * x l j) ≤ ∑ l, M.b l := by
          refine Finset.sum_le_sum fun l _ => le_trans ?_ (RAREPricing.Dev.Basic.dem_budget M .rivalrous q x hx l)
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun m' => q m' * x l m') (Finset.subset_univ {j, k})
            (fun m' _ _ => mul_nonneg (hq m') (hxnn l m'))
          rw [Finset.sum_pair (Ne.symm hkj)] at this
          linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
        rw [hrev, hqk] at *
        simpa [hB, Market.totalBudget] using h1
      have hS2 : ∑ l, x l k < 1 - 2 * η := by
        have h1 : B * ∑ l, x l k < B - a := by linarith
        have h2 : 2 * η * B ≤ a := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast M.one_le_n
          nlinarith
        by_contra hc
        push Not at hc
        nlinarith
      refine ⟨?_, fun _ => by linarith⟩
      have : x i k ≤ ∑ l, x l k :=
        Finset.single_le_sum (f := fun l => x l k) (fun l _ => hxnn l k) (Finset.mem_univ i)
      linarith
  -- the modified bundle
  set y : Fin m → ℝ := x i - (x i j) • (Pi.single j (1 : ℝ) : Fin m → ℝ)
    + η • (Pi.single k (1 : ℝ) : Fin m → ℝ) with hy
  have hyk : ∀ m', y m' = x i m' - (if m' = j then x i j else 0) + (if m' = k then η else 0) := by
    intro m'
    by_cases h1 : m' = j
    · subst h1; simp [hy, Ne.symm hkj]
    · by_cases h2 : m' = k
      · subst h2; simp [hy, h1]
      · simp [hy, h1, h2]
  have hyc : y ∈ cube m := by
    refine ⟨fun m' => ?_, fun m' => ?_⟩
    · show 0 ≤ y m'
      rw [hyk]
      have := hxnn i m'
      split_ifs <;> subst_vars <;> linarith
    · show y m' ≤ 1
      rw [hyk]
      have h5 : x i m' ≤ 1 := hxc.2 m'
      have h6 := hxnn i m'
      have h7 := hroom.1
      split_ifs with h1 h2 h2
      · exact absurd (h2.symm.trans h1) hkj
      · subst h1; linarith
      · subst h2; linarith
      · linarith
  have hcost : ∑ m', q m' * y m' ≤ M.b i := by
    have : ∑ m', q m' * y m' = ∑ m', q m' * x i m' - q j * x i j + η * q k := by
      simp only [hyk, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [this, hqk]
    have := mul_pos hηpos hBpos
    linarith
  have hnorm : ‖y - (x i + η • (Pi.single k (1 : ℝ) : Fin m → ℝ))‖ < δ := by
    rw [pi_norm_lt_iff hδpos]
    intro m'
    have : (y - (x i + η • (Pi.single k (1 : ℝ) : Fin m → ℝ))) m' = -(if m' = j then x i j else 0) := by
      rw [Pi.sub_apply, hyk, RAREPricing.Dev.Basic.bump_apply]; ring
    rw [this, norm_neg, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg hxij0]; exact hxijδ
    · simpa using hδpos
  have hlt := hδP (i, k) 0 ⟨le_rfl, zero_le_one⟩ (x i) hxc y hyc hroom.1
    (lt_of_lt_of_le hnorm (hδle (i, k)))
  refine RAREPricing.Dev.Basic.dem_no_improve M s q hq x hx i y hyc hcost ?_ hlt
  intro hs m'
  have hst := RAREPricing.Dev.Basic.dem_stock M s q x hx hs m'
  have hSk := hroom.2 hs
  rw [hyk]
  split_ifs with h1 h2 h2
  · exact absurd (h2.symm.trans h1) hkj
  · subst h1; linarith
  · subst h2; linarith
  · linarith

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_6 := @RAREPricing.Existence.chk_lemma_6
