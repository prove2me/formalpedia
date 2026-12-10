-- Prove2me | solution 1 for BlumeMayle2026.prop11
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:33:51.295216+00:00
-- url     : https://prove2.me/submissions/baf6e323-a427-4ba3-8094-db4bdf5db823

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_03.hex_0f.Thm_BlumeMayle2026_lemma10
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

/-- Two cubics with roots `a₁ < a₂ < a₃` and `c₁ < c₂ < c₃` that differ by a positive constant
have interlacing roots. -/
theorem interlace {a1 a2 a3 c1 c2 c3 : ℤ} (ha : a1 < a2) (ha' : a2 < a3) (hc : c1 < c2)
    (hc' : c2 < c3) (e1 : a1 + a2 + a3 = c1 + c2 + c3)
    (e2 : a1 * a2 + a1 * a3 + a2 * a3 = c1 * c2 + c1 * c3 + c2 * c3)
    (hlt : a1 * a2 * a3 < c1 * c2 * c3) : a1 < c1 ∧ c2 < a2 ∧ a3 < c3 := by
  have key : ∀ x, (x - a1) * (x - a2) * (x - a3) =
      (x - c1) * (x - c2) * (x - c3) + (c1 * c2 * c3 - a1 * a2 * a3) := fun x => by
    linear_combination (-x ^ 2) * e1 + x * e2
  have r1 : 0 < (c1 - a1) * (c1 - a2) * (c1 - a3) := by linarith [key c1]
  have r2 : 0 < (c2 - a1) * (c2 - a2) * (c2 - a3) := by linarith [key c2]
  have r3 : 0 < (c3 - a1) * (c3 - a2) * (c3 - a3) := by linarith [key c3]
  have s1 : (a1 - c1) * (a1 - c2) * (a1 - c3) < 0 := by linarith [key a1]
  have s2 : (a2 - c1) * (a2 - c2) * (a2 - c3) < 0 := by linarith [key a2]
  have s3 : (a3 - c1) * (a3 - c2) * (a3 - c3) < 0 := by linarith [key a3]
  simp only [mul_pos_iff, mul_neg_iff] at r1 r2 r3 s1 s2 s3
  omega

theorem exists_primes_lt {n : ℕ} (hn : IsProdThreeDistinctPrimes n) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧ n = a * b * c := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, rfl⟩ := hn
  rcases hpq.lt_or_gt with h1 | h1 <;> rcases hpr.lt_or_gt with h2 | h2 <;>
    rcases hqr.lt_or_gt with h3 | h3
  all_goals first
    | exact ⟨p, q, r, by omega, by omega, hp, hq, hr, rfl⟩
    | exact ⟨p, r, q, by omega, by omega, hp, hr, hq, by ring⟩
    | exact ⟨q, p, r, by omega, by omega, hq, hp, hr, by ring⟩
    | exact ⟨q, r, p, by omega, by omega, hq, hr, hp, by ring⟩
    | exact ⟨r, p, q, by omega, by omega, hr, hp, hq, by ring⟩
    | exact ⟨r, q, p, by omega, by omega, hr, hq, hp, by ring⟩

theorem exists_config_of_jump {n h : ℕ} (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) (hj : Jump n h) :
    ∃ p b c d e f : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ d + e = b + c + f ∧
      d * e = b * c + b * f + c * f ∧ p.Prime ∧ (p + b).Prime ∧ (p + c).Prime ∧
      (p + d).Prime ∧ (p + e).Prime ∧ (p + f).Prime ∧ n = p * (p + d) * (p + e) ∧
      n + h = (p + b) * (p + c) * (p + f) := by
  obtain ⟨a1, a2, a3, h12, h23, pa1, pa2, pa3, hn⟩ := exists_primes_lt hn
  obtain ⟨c1, c2, c3, k12, k23, pc1, pc2, pc3, he⟩ := exists_primes_lt hnh
  obtain ⟨e1, e2⟩ := (lemma10 pa1 pa2 pa3 h12.ne (by omega) h23.ne pc1 pc2 pc3 k12.ne
    (by omega) k23.ne hn he).1 hj
  have hlt : a1 * a2 * a3 < c1 * c2 * c3 := by omega
  zify at h12 h23 k12 k23 e1 e2 hlt
  obtain ⟨o1, o2, o3⟩ := interlace h12 h23 k12 k23 e1 e2 hlt
  obtain ⟨b, rfl⟩ : ∃ b, c1 = a1 + b := ⟨c1 - a1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, c2 = a1 + c := ⟨c2 - a1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, a2 = a1 + d := ⟨a2 - a1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, a3 = a1 + e := ⟨a3 - a1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, c3 = a1 + f := ⟨c3 - a1, by omega⟩
  have h1 : d + e = b + c + f := by omega
  have h2 : d * e = b * c + b * f + c * f := by
    zify at h1 ⊢
    push_cast at e2
    linear_combination e2 - 2 * a1 * h1
  exact ⟨a1, b, c, d, e, f, by omega, by omega, by omega, by omega, by omega, h1, h2, pa1, pc1,
    pc2, pa2, pa3, pc3, hn, he⟩

theorem solution (n h : ℕ) (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) :
    (Jump n h ↔ ∃ p b c d e f : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ d + e = b + c + f ∧
      d * e = b * c + b * f + c * f ∧ p.Prime ∧ (p + b).Prime ∧ (p + c).Prime ∧
      (p + d).Prime ∧ (p + e).Prime ∧ (p + f).Prime ∧ n = p * (p + d) * (p + e) ∧
      n + h = (p + b) * (p + c) * (p + f)) ∧
    (∀ p b c d e f : ℕ, 0 < b → b < c → c < d → d < e → e < f → d + e = b + c + f →
      d * e = b * c + b * f + c * f → p.Prime → (p + b).Prime → (p + c).Prime →
      (p + d).Prime → (p + e).Prime → (p + f).Prime → n = p * (p + d) * (p + e) →
      n + h = (p + b) * (p + c) * (p + f) →
      h = b * c * f ∧ Even b ∧ Even c ∧ Even d ∧ Even e ∧ Even f) := by
  refine ⟨⟨exists_config_of_jump hh hn hnh, ?_⟩, ?_⟩
  · rintro ⟨p, b, c, d, e, f, h0, hbc, hcd, hde, hef, h1, h2, hp, hpb, hpc, hpd, hpe, hpf, hn',
      hnh'⟩
    exact (lemma10 hp hpd hpe (by omega) (by omega) (by omega) hpb hpc hpf (by omega) (by omega)
      (by omega) hn' hnh').2 ⟨by omega, by nlinarith⟩
  · rintro p b c d e f h0 hbc hcd hde hef h1 h2 hp hpb hpc hpd hpe hpf rfl hnh'
    refine ⟨?_, ?_⟩
    · zify at h1 h2 hnh' ⊢
      linear_combination hnh' - p ^ 2 * h1 - p * h2
    · have := hp.two_le
      have := hpb.eq_two_or_odd
      have := hpc.eq_two_or_odd
      have := hpd.eq_two_or_odd
      have := hpe.eq_two_or_odd
      have := hpf.eq_two_or_odd
      -- `p = 2` would make `b, …, f` all odd, contradicting `d + e = b + c + f`.
      simp only [Nat.even_iff]
      omega
