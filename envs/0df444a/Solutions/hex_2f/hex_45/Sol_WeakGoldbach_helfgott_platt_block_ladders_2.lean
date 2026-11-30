-- Prove2me | solution 2 for WeakGoldbach.helfgott_platt_block_ladders
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:28:16.838775+00:00
-- url     : https://prove2.me/submissions/9c90791f-768f-413d-beb1-781e8882540b

import Mathlib
import Theorems.hex_33.hex_6b.Thm_BroughanRH_schoenfeldPsi

private lemma win (x : ℕ)
    (hx : x + 2 * 10 ^ 18 ≤ 8875694145621773516800000000000) :
    ∃ p : ℕ, x < p ∧ p < x + 2 * 10 ^ 18 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge x 74 with h | h
  · exact ⟨79, by omega, by omega, by norm_num⟩
  by_contra hno
  push Not at hno
  set y : ℕ := x + 2 * 10 ^ 18 - 1 with hy
  have hxy : x ≤ y := by omega
  have hyle : y ≤ 8875694145621773516800000000000 := by omega
  have hth : Chebyshev.theta (y : ℝ) = Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
    · intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hp'
      have hpy := hp.1.2
      have hxp : x < p := by by_contra hc; exact hp' ⟨⟨Nat.zero_le _, by omega⟩, hp.2⟩
      exact absurd hp.2 (hno p hxp (by omega))
  have E : ∀ z : ℕ, 74 ≤ z → z ≤ 8875694145621773516800000000000 →
      Real.sqrt z ≤ 3 * 10 ^ 15 ∧ 0 ≤ Real.log z ∧ Real.log z ≤ 72 := by
    intro z h1 h2
    have hz : (z : ℝ) ≤ 8875694145621773516800000000000 := by exact_mod_cast h2
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    refine ⟨?_, Real.log_nonneg hz1, ?_⟩
    · rw [Real.sqrt_le_left (by norm_num)]; linarith
    · have : Real.log z ≤ Real.log ((2 : ℝ) ^ 103) := Real.log_le_log (by linarith) (by norm_num; linarith)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      push_cast at *; linarith
  have S : ∀ z : ℕ, 74 ≤ z → z ≤ 8875694145621773516800000000000 →
      |Chebyshev.psi (z : ℝ) - z| < 7 * 10 ^ 17 := by
    intro z h1 h2
    obtain ⟨a, b, c⟩ := E z h1 h2
    have hz : (74 : ℝ) ≤ z := by exact_mod_cast h1
    refine (BroughanRH.schoenfeldPsi z (by norm_num; linarith)).trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have hpi := Real.pi_gt_three
    calc √(z : ℝ) * Real.log z ^ 2 ≤ (3 * 10 ^ 15) * 72 ^ 2 :=
          mul_le_mul a (pow_le_pow_left₀ b c 2) (by positivity) (by norm_num)
      _ ≤ 7 * 10 ^ 17 * (8 * Real.pi) := by norm_num; linarith
  have hxle : x ≤ 8875694145621773516800000000000 := hxy.trans hyle
  have hA := abs_lt.1 (S x h hxle)
  have hB := abs_lt.1 (S y (by omega) hyle)
  obtain ⟨a, b, c⟩ := E y (by omega) hyle
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have h1 := (abs_le.1 (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hy1)).2
  have h2 : 2 * √(y : ℝ) * Real.log y ≤ 2 * (3 * 10 ^ 15) * 72 :=
    mul_le_mul (by linarith) c b (by norm_num)
  have h3 := Chebyshev.theta_le_psi (x : ℝ)
  have h4 : (y : ℝ) = x + 2 * 10 ^ 18 - 1 := by
    rw [hy, Nat.cast_sub (by omega)]; push_cast; ring
  linarith [hA.1, hA.2, hB.1, hB.2]

private lemma nth_le {m q : ℕ} (hq : q.Prime) (h : m ≤ q) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime m) ≤ q := by
  conv_rhs => rw [← Nat.nth_count hq]
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (Nat.count_monotone _ h)

theorem solution (b : ℕ) (hb : b < 492700) :
    ∃ (k : ℕ) (p : ℕ → ℕ),
      (∀ i, i ≤ k → Nat.Prime (p i)) ∧
      (b*18014398509481984000000000 < p 0 ∧
        p 0 ≤ b*18014398509481984000000000 + 2*10^18) ∧
      (∀ i, i < k → p i < p (i+1) ∧ p (i+1) < p i + 4*10^18) ∧
      (p k ≤ (b+1)*18014398509481984000000000 ∧
        (b+1)*18014398509481984000000000 < p k + 2*10^18) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOf_prime
  obtain ⟨a, ha⟩ : ∃ a, a = b * 18014398509481984000000000 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (b + 1) * 18014398509481984000000000 := ⟨_, rfl⟩
  rw [← ha, ← he]
  have heT : e ≤ 8875694145621773516800000000000 := by omega
  -- the ladder of all primes in (a, e]: indices i₀ to j
  set i₀ := Nat.count Nat.Prime (a + 1) with hi₀
  have h0 : a < Nat.nth Nat.Prime i₀ := Nat.le_nth_count Nat.infinite_setOf_prime (a + 1)
  obtain ⟨q₀, q1, q2, hq₀⟩ := win a (by omega)
  obtain ⟨q, r1, r2, hq⟩ := win (e - 2 * 10 ^ 18) (by omega)
  have hc1 : Nat.count Nat.Prime q < Nat.count Nat.Prime (e + 1) := Nat.count_strict_mono hq (by omega)
  have hc0 : i₀ ≤ Nat.count Nat.Prime q := Nat.count_monotone _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j, Nat.count Nat.Prime (e + 1) = j + 1 := ⟨Nat.count Nat.Prime (e + 1) - 1, by omega⟩
  have hje : Nat.nth Nat.Prime j ≤ e := Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (show j < Nat.count Nat.Prime (e + 1) by omega))
  have hqj : q ≤ Nat.nth Nat.Prime j := by
    conv_lhs => rw [← Nat.nth_count hq]
    exact hmono.monotone (by omega)
  have hij : i₀ + (j - i₀) = j := by omega
  refine ⟨j - i₀, fun i => Nat.nth Nat.Prime (i₀ + i), fun i _ => Nat.prime_nth_prime _,
    ⟨h0, (nth_le hq₀ (by omega)).trans (by omega)⟩, fun i hi => ⟨hmono (by omega), ?_⟩, ?_, ?_⟩
  · show Nat.nth Nat.Prime (i₀ + (i + 1)) < Nat.nth Nat.Prime (i₀ + i) + 4 * 10 ^ 18
    have hle : Nat.nth Nat.Prime (i₀ + (i + 1)) ≤ Nat.nth Nat.Prime j := hmono.monotone (by omega)
    rcases Nat.lt_or_ge 8875694145621773516800000000000 (Nat.nth Nat.Prime (i₀ + i) + 2 * 10 ^ 18) with h | h
    · omega
    · obtain ⟨s, s1, s2, hs⟩ := win _ h
      have : Nat.nth Nat.Prime (i₀ + (i + 1)) ≤ s := by
        rw [← Nat.nth_count hs] at s1 ⊢
        exact hmono.monotone (hmono.lt_iff_lt.1 s1)
      omega
  · show Nat.nth Nat.Prime (i₀ + (j - i₀)) ≤ e
    rw [hij]; exact hje
  · show e < Nat.nth Nat.Prime (i₀ + (j - i₀)) + 2 * 10 ^ 18
    rw [hij]; omega
