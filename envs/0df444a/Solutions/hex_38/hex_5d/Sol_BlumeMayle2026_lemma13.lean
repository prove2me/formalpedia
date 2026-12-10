-- Prove2me | solution 1 for BlumeMayle2026.lemma13
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:56.507246+00:00
-- url     : https://prove2.me/submissions/68a2b980-4603-400f-89c5-98ee0f3b9002

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

theorem solution (b c d e f p : ℕ) (hb : Even b) (hc : Even c) (hd : Even d) (he : Even e)
    (hf : Even f) (h0 : 0 < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : d + e = b + c + f) (h2 : d * e = b * c + b * f + c * f) (_hp : p.Prime)
    (hpb : (p + b).Prime) (hpc : (p + c).Prime) (hpd : (p + d).Prime) (hpe : (p + e).Prime)
    (hpf : (p + f).Prime) : 16 ≤ b * c ∧ 20 ≤ f ∧ 320 ≤ b * c * f := by
  have not_three_dvd : ∀ q : ℕ, q.Prime → 3 < q → ¬ 3 ∣ q := fun q hq hlt hdvd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hdvd
    omega
  have sum_ge_five : ∀ u v : ℕ, u < v → 4 ≤ u * v → 5 ≤ u + v := fun u v huv hmul => by
    by_contra!
    have hu : u ≤ 1 := by omega
    interval_cases u <;> omega
  obtain ⟨B, rfl⟩ := hb
  obtain ⟨C, rfl⟩ := hc
  obtain ⟨D, rfl⟩ := hd
  obtain ⟨E, rfl⟩ := he
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨x, rfl⟩ : ∃ x, D = B + C + x := ⟨D - (B + C), by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, E = B + C + y := ⟨E - (B + C), by omega⟩
  obtain rfl : F = B + C + x + y := by omega
  -- With s = b + c the two hypotheses combine to (d - s) * (e - s) = b * c; this is it halved.
  have hxy : x * y = B * C := by linarith
  have hBC : 4 ≤ B * C := by
    by_contra!
    have hB : B = 1 := by nlinarith
    have hx : x = 1 := by nlinarith
    subst hB hx
    obtain rfl : y = C := by linarith
    -- (b, c, d, e, f) is now (2, 4, 8, 10, 12) or (2, 6, 10, 14, 16); mod 3, c..f hit 0, 1, 2.
    have hc3 := not_three_dvd _ hpc (by omega)
    have hd3 := not_three_dvd _ hpd (by omega)
    have he3 := not_three_dvd _ hpe (by omega)
    have hf3 := not_three_dvd _ hpf (by omega)
    omega
  have hF : 10 ≤ B + C + x + y := by
    have := sum_ge_five B C (by omega) hBC
    have := sum_ge_five x y (by omega) (hxy ▸ hBC)
    omega
  exact ⟨by linarith, by omega, by nlinarith [Nat.mul_le_mul hBC hF]⟩
