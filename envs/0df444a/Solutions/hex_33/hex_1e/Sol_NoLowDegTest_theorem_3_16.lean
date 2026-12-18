-- Prove2me | solution 1 for NoLowDegTest.theorem_3_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:30:05.770484+00:00
-- url     : https://prove2.me/submissions/9485047a-0d61-4a60-a742-3d542e9b94c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_42.hex_1b.Thm_NoLowDegTest_lemma_3_15

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace T316

lemma sum_choose_le_rmCount {q : ℕ} [hq : Fact q.Prime] (r k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), r.choose j ≤ TwoFoldOPI.Supplement.rmCount q r k := by
  classical
  have h1 : 1 < q := hq.out.one_lt
  have hc : ∑ j ∈ Finset.range (k + 1), r.choose j =
      ((Finset.range (k + 1)).sigma fun j => (Finset.univ : Finset (Fin r)).powersetCard j).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  unfold TwoFoldOPI.Supplement.rmCount
  let f : (Σ _ : ℕ, Finset (Fin r)) → (Fin r → Fin q) :=
    fun S i => if i ∈ S.2 then ⟨1, h1⟩ else ⟨0, by omega⟩
  apply Finset.card_le_card_of_injOn f
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : ∑ i, ((f S i : Fin q) : ℕ) = S.2.card := by
      have e : ∀ i, ((f S i : Fin q) : ℕ) = if i ∈ S.2 then 1 else 0 := by
        intro i; simp only [f]; split_ifs <;> rfl
      simp only [e]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    omega
  · intro S hS S' hS' hSS'
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hS hS'
    have h2 : S.2 = S'.2 := by
      ext i
      have := congrFun hSS' i
      simp only [f] at this
      by_cases h : i ∈ S.2 <;> by_cases h' : i ∈ S'.2 <;> simp_all [Fin.ext_iff]
    have h3 : S.1 = S'.1 := by rw [← hS.2.2, ← hS'.2.2, h2]
    exact Sigma.ext h3 (heq_of_eq h2)

lemma sum_choose_le_two_pow (r K : ℕ) : ∑ j ∈ Finset.range K, r.choose j ≤ 2 ^ r := by
  calc ∑ j ∈ Finset.range K, r.choose j ≤ ∑ j ∈ Finset.range (K + r + 1), r.choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    _ = ∑ j ∈ Finset.range (r + 1), r.choose j + ∑ j ∈ Finset.Ico (r + 1) (K + r + 1), r.choose j := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    _ = 2 ^ r := by
        rw [Nat.sum_range_choose, Finset.sum_eq_zero, add_zero]
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact Nat.choose_eq_zero_of_lt (by omega)

lemma two_pow_le_rmCount {q : ℕ} [hq : Fact q.Prime] (r : ℕ) (hr : 1 ≤ r) :
    2 ^ r ≤ 2 * TwoFoldOPI.Supplement.rmCount q r (r - 1) := by
  have h1 := sum_choose_le_rmCount (q := q) r (r - 1)
  have h2 : ∑ j ∈ Finset.range (r - 1 + 1), r.choose j + 1 = 2 ^ r := by
    rw [show r - 1 + 1 = r by omega, ← Nat.sum_range_choose r, Finset.sum_range_succ,
      Nat.choose_self]
  have h3 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  omega

end T316

/-- Theorem 3.16, arXiv:2608.00265v1, p. 17: fix `ε < 1 − π/4` and set `d₀ = ⌊(d−1)/2⌋`. For all
sufficiently large `m`, every `ε`-tester for `P_{RM_q[m,d]}` requires `Ω(binom(⌊m/2⌋, ≤ d₀))` copies,
where `binom(r, ≤ d₀) = ∑_{j ≤ d₀} binom(r, j)`; the constant and the threshold depend on `ε` only
(uniform in the prime `q` and in `d ≥ 1`). -/
theorem solution (ε : ℝ) (hε : ε < 1 - Real.pi / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (q : ℕ) [Fact q.Prime] (d : ℕ), 1 ≤ d →
      ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
        IsTester (PC (RM q m d)) ε k M →
        c * (∑ j ∈ Finset.range ((d - 1) / 2 + 1), ((m / 2).choose j : ℝ)) ≤ k := by
  obtain ⟨c, hc, m0, h315⟩ := lemma_3_15 ε hε
  refine ⟨c / 2, by linarith, max m0 2, ?_⟩
  intro m hm q _ d hd k M hM
  have hm0 : m0 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  set r := m / 2 with hr
  have hr1 : 1 ≤ r := by omega
  set d0 := min ((d - 1) / 2) (r - 1) with hd0
  have hd0a : d0 ≤ (d - 1) / 2 := min_le_left _ _
  have hd0b : d0 ≤ r - 1 := min_le_right _ _
  have hcond1 : 2 * d0 + 2 ≤ m * (q - 1) := by
    have : m ≤ m * (q - 1) := Nat.le_mul_of_pos_right m (by omega)
    omega
  have hcond2 : 2 * d0 + 1 ≤ d := by omega
  have hk := h315 m hm0 q d d0 hcond1 hcond2 r (Nat.div_le_self _ _) k M hM
  set S : ℕ := ∑ j ∈ Finset.range ((d - 1) / 2 + 1), r.choose j with hS
  have hSR : (∑ j ∈ Finset.range ((d - 1) / 2 + 1), (r.choose j : ℝ)) = (S : ℝ) := by
    rw [hS]; push_cast; rfl
  rw [hSR]
  -- `S ≤ 2 * rmCount q r d0`
  have hS1 : S ≤ 2 * TwoFoldOPI.Supplement.rmCount q r d0 := by
    rcases le_total ((d - 1) / 2) (r - 1) with h | h
    · have e : d0 = (d - 1) / 2 := by rw [hd0, min_eq_left h]
      have := T316.sum_choose_le_rmCount (q := q) r ((d - 1) / 2)
      rw [e]; omega
    · have e : d0 = r - 1 := by rw [hd0, min_eq_right h]
      rw [e]
      have h1 := T316.sum_choose_le_two_pow r ((d - 1) / 2 + 1)
      have h2 := T316.two_pow_le_rmCount (q := q) r hr1
      omega
  -- `S ≤ q ^ r ≤ q ^ (m - r)` and `S ≤ q ^ (m/2)`
  have hS2 : S ≤ q ^ r := by
    have h1 := T316.sum_choose_le_two_pow r ((d - 1) / 2 + 1)
    have h2 : 2 ^ r ≤ q ^ r := Nat.pow_le_pow_left hq2 r
    omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hS3 : (S : ℝ) ≤ (q : ℝ) ^ (m - r) := by
    have : q ^ r ≤ q ^ (m - r) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans hS2 this
  have hS4 : (S : ℝ) ≤ (q : ℝ) ^ ((m : ℝ) / 2) := by
    have h1 : (S : ℝ) ≤ (q : ℝ) ^ r := by exact_mod_cast hS2
    refine le_trans h1 ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    exact Nat.cast_div_le
  have hS1' : (S : ℝ) / 2 ≤ (TwoFoldOPI.Supplement.rmCount q r d0 : ℝ) := by
    have : (S : ℝ) ≤ 2 * (TwoFoldOPI.Supplement.rmCount q r d0 : ℝ) := by exact_mod_cast hS1
    linarith
  have hmin : (S : ℝ) / 2 ≤ min (TwoFoldOPI.Supplement.rmCount q r d0 : ℝ)
      (min ((q : ℝ) ^ (m - r)) ((q : ℝ) ^ ((m : ℝ) / 2))) := by
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    refine le_min hS1' (le_min ?_ ?_) <;> linarith
  calc c / 2 * (S : ℝ) = c * ((S : ℝ) / 2) := by ring
    _ ≤ c * min (TwoFoldOPI.Supplement.rmCount q r d0 : ℝ)
        (min ((q : ℝ) ^ (m - r)) ((q : ℝ) ^ ((m : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hmin hc.le
    _ ≤ k := hk
