-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.appendix_C_singleton_check
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:53:22.789235+00:00
-- url     : https://prove2.me/submissions/67e07185-7cdc-4713-b7f0-02cafc60a43a

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis
import Theorems.hex_9b.hex_ee.Thm_WeightedThreeSetPacking_Main_lemma_4_7

open WeightedThreeSetPacking.Main


namespace L45cert

lemma a_val : a = 5433 / 10000 := rfl
lemma c_val : c = 773 / 1250 := rfl
lemma q_val : q = (5433 / 10000 : ℝ) ^ 2 := rfl

/-- β-branch: the blocker mass alone pays for the target. -/
lemma via_beta (m K H lo x s β : ℝ) (hx : 0 ≤ x) (hs : lo ≤ s) (hsq : s ≤ q)
    (hx2 : x ^ 2 ≤ m * (1 + H * q ^ 2 + s ^ 2)) (hβ : H * q + s ≤ β)
    (hpos : 0 ≤ K - c + a * (H * q + lo))
    (hglo : 4 * m * (1 + H * q ^ 2 + lo ^ 2) ≤ (K - c + a * (H * q + lo)) ^ 2)
    (hgq : 4 * m * (1 + H * q ^ 2 + q ^ 2) ≤ (K - c + a * (H * q + q)) ^ 2)
    (hconc : a ^ 2 ≤ 4 * m) (hlq : lo ≤ q) (ha : 0 ≤ a) :
    c ≤ K - 2 * x + a * max β (x - 1) := by
  have hg : 4 * m * (1 + H * q ^ 2 + s ^ 2) ≤ (K - c + a * (H * q + s)) ^ 2 := by
    rcases eq_or_lt_of_le hlq with hEq | hlt
    · have : s = q := le_antisymm hsq (hEq ▸ hs)
      subst this; exact hgq
    · -- concavity in s: interpolate between lo and q
      have hprod : 0 ≤ (s - lo) * (q - s) := mul_nonneg (by linarith) (by linarith)
      have hql : 0 < q - lo := by linarith
      -- g(s) * (q - lo) = g(lo) (q - s) + g(q) (s - lo) + (4m - a^2)(s-lo)(q-s)(q-lo)
      have key : ((K - c + a * (H * q + s)) ^ 2 - 4 * m * (1 + H * q ^ 2 + s ^ 2)) * (q - lo) =
          ((K - c + a * (H * q + lo)) ^ 2 - 4 * m * (1 + H * q ^ 2 + lo ^ 2)) * (q - s) +
          ((K - c + a * (H * q + q)) ^ 2 - 4 * m * (1 + H * q ^ 2 + q ^ 2)) * (s - lo) +
          (4 * m - a ^ 2) * ((s - lo) * (q - s)) * (q - lo) := by ring
      have h1 : 0 ≤ ((K - c + a * (H * q + lo)) ^ 2 - 4 * m * (1 + H * q ^ 2 + lo ^ 2)) * (q - s) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ ((K - c + a * (H * q + q)) ^ 2 - 4 * m * (1 + H * q ^ 2 + q ^ 2)) * (s - lo) :=
        mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ (4 * m - a ^ 2) * ((s - lo) * (q - s)) * (q - lo) :=
        mul_nonneg (mul_nonneg (by linarith) hprod) hql.le
      have : 0 ≤ ((K - c + a * (H * q + s)) ^ 2 - 4 * m * (1 + H * q ^ 2 + s ^ 2)) * (q - lo) := by
        rw [key]; linarith
      have := nonneg_of_mul_nonneg_left this hql
      linarith
  have hbase : 0 ≤ K - c + a * (H * q + s) := by nlinarith
  have h2x : 2 * x ≤ K - c + a * (H * q + s) := by
    have : (2 * x) ^ 2 ≤ (K - c + a * (H * q + s)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hbase (by norm_num)).1 this
  have : a * (H * q + s) ≤ a * max β (x - 1) :=
    mul_le_mul_of_nonneg_left (le_trans hβ (le_max_left _ _)) ha
  linarith

/-- x-branch: the talon excess `x - 1` alone pays for the target. -/
lemma via_x (m K H lo2 x s β : ℝ) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ m * (1 + H * q ^ 2 + s ^ 2))
    (hs : s ^ 2 ≤ lo2) (hm : 0 ≤ m)
    (hlo : m * (1 + H * q ^ 2 + lo2) ≤ ((K - a - c) / (2 - a)) ^ 2)
    (hx0 : 0 ≤ (K - a - c) / (2 - a)) (ha : 0 ≤ a) (ha2 : a < 2) :
    c ≤ K - 2 * x + a * max β (x - 1) := by
  have hxx : x ^ 2 ≤ ((K - a - c) / (2 - a)) ^ 2 := by nlinarith
  have hxle : x ≤ (K - a - c) / (2 - a) := (pow_le_pow_iff_left₀ hx hx0 (by norm_num)).1 hxx
  have h2 : (2 - a) * x ≤ K - a - c := by
    rw [le_div_iff₀ (by linarith)] at hxle; linarith
  have : a * (x - 1) ≤ a * max β (x - 1) := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
  nlinarith

/-- Reduced form of the finite check (Appendix C): only an upper bound on `x²` is needed. -/
lemma reduced (m h : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (hh : h ≤ 2 * m) (x s β : ℝ)
    (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hsq : s ≤ q)
    (hx2 : x ^ 2 ≤ (m : ℝ) * (1 + (h : ℝ) * q ^ 2 + s ^ 2)) (hβ : (h : ℝ) * q + s ≤ β) :
    c ≤ (m : ℝ) + 1 - 2 * x + (3 - (m : ℝ)) * (1 - a) + a * max β (x - 1) := by
  have ha : (0 : ℝ) ≤ a := by rw [a_val]; norm_num
  have ha2 : a < 2 := by rw [a_val]; norm_num
  have hq : q = (5433 / 10000 : ℝ) ^ 2 := q_val
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (m : ℝ) + 1 + (3 - (m : ℝ)) * (1 - a) := ⟨_, rfl⟩
  suffices H : c ≤ K - 2 * x + a * max β (x - 1) by rw [hK] at H; linarith
  have hsq2 : s ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hs0 hsq 2
  interval_cases m <;> interval_cases h
  · exact via_beta 1 K 0 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 1 K 1 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 1 K 2 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 2 K 0 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 2 K 1 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 2 K 2 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 2 K 3 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 2 K 4 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_x 3 K 0 (q^2) x s β hx (by push_cast at hx2; linarith) (hsq2) (by norm_num)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) ha ha2
  · exact via_x 3 K 1 (q^2) x s β hx (by push_cast at hx2; linarith) (hsq2) (by norm_num)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) ha ha2
  · exact via_x 3 K 2 (q^2) x s β hx (by push_cast at hx2; linarith) (hsq2) (by norm_num)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) ha ha2
  · by_cases hs1 : s ≤ 639/10000
    · exact via_x 3 K 3 ((639/10000:ℝ)^2) x s β hx (by push_cast at hx2; linarith) (pow_le_pow_left₀ hs0 hs1 2) (by norm_num)
          (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) ha ha2
    · exact via_beta 3 K 3 (639/10000) x s β hx (by linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
          (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
          (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 3 K 4 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 3 K 5 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha
  · exact via_beta 3 K 6 0 x s β hx (by norm_num; linarith) hsq (by push_cast at hx2; linarith) (by push_cast at hβ; linarith)
      (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q]) (by norm_num [hK, a, c, q])
      (by rw [a_val]; norm_num) (by rw [q_val]; norm_num) ha

end L45cert

open L45cert in
theorem solution (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 3) (x : ℝ) (hx : 0 ≤ x)
    (hfeas : requiredSquareMass m x ≤ 2 * (m : ℝ) * q ^ 2) :
    c ≤ (m : ℝ) + 1 - 2 * x + (3 - (m : ℝ)) * (1 - a) +
      a * max (betaMinimum m (requiredSquareMass m x)) (x - 1) := by
  set S := requiredSquareMass m x with hSdef
  have hq : (0 : ℝ) < q := by rw [q_val]; norm_num
  have hq2 : (0 : ℝ) < q ^ 2 := by positivity
  have hS0 : 0 ≤ S := le_max_right _ _
  set h : ℕ := ⌊S / q ^ 2⌋₊ with hh
  set θ : ℝ := S - (h : ℝ) * q ^ 2 with hθ
  have hfl1 : (h : ℝ) ≤ S / q ^ 2 := Nat.floor_le (div_nonneg hS0 hq2.le)
  have hfl2 : S / q ^ 2 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hθ0 : 0 ≤ θ := by
    have := (le_div_iff₀ hq2).1 hfl1; simp only [hθ]; linarith
  have hθq : θ < q ^ 2 := by
    have := (div_lt_iff₀ hq2).1 hfl2; simp only [hθ]; nlinarith
  have hdec : S = (h : ℝ) * q ^ 2 + θ := by simp only [hθ]; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨hval, -⟩ := lemma_4_7 m S ⟨hS0, hfeas⟩ h θ hdec ⟨hθ0, hθq⟩
  rw [hval]
  have hhm : h ≤ 2 * m := by
    have : (h : ℝ) * q ^ 2 ≤ 2 * (m : ℝ) * q ^ 2 := by linarith
    have : (h : ℝ) ≤ 2 * (m : ℝ) := le_of_mul_le_mul_right this hq2
    exact_mod_cast this
  have hs0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
  have hsq : Real.sqrt θ ≤ q := by
    rw [Real.sqrt_le_left hq.le]; exact hθq.le
  have hss : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm.1
  have hx2 : x ^ 2 ≤ (m : ℝ) * (1 + (h : ℝ) * q ^ 2 + Real.sqrt θ ^ 2) := by
    rw [hss]
    have : x ^ 2 / m - 1 ≤ S := le_max_left _ _
    have : x ^ 2 / m ≤ 1 + (h : ℝ) * q ^ 2 + θ := by linarith
    rwa [div_le_iff₀ hmpos, mul_comm] at this
  exact reduced m h hm.1 hm.2 hhm x (Real.sqrt θ) _ hx hs0 hsq hx2 le_rfl
