-- Prove2me | solution 1 for Young.Hybrid.family_spaced
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:06.683036+00:00
-- url     : https://prove2.me/submissions/1989d4ee-576a-4041-bea3-b66438bc4eaa

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/





theorem mem_familyIndex {Q k : ℕ} {p : Σ _ : ℕ, ℕ × ℕ} :
    p ∈ familyIndex Q k ↔ ((1 ≤ p.1 ∧ p.1 ≤ Q) ∧ Nat.Coprime p.1 k) ∧
      (p.2.1 < p.1 ∧ Nat.Coprime p.2.1 p.1) ∧ p.2.2 < k := by
  simp [familyIndex, mem_sigma, mem_filter, mem_product]





/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]







end zmod

/-! ### One modulus `q` -/









end Young.Hybrid



open Finset ElliottHalberstam
open Young
open Young.Hybrid

/-- The points `b/q − s/k` are `1/(Q²k)`-separated modulo `1`. -/
theorem solution {Q k : ℕ} (hk : 1 ≤ k) :
    ∀ p ∈ familyIndex Q k, ∀ p' ∈ familyIndex Q k, p ≠ p' →
      1 / ((Q : ℝ) ^ 2 * k) ≤ distInt (familyPoint k p - familyPoint k p') := by
  rintro ⟨q, b, s⟩ hp ⟨q', b', s'⟩ hp' hne
  rw [mem_familyIndex] at hp hp'
  obtain ⟨⟨⟨hq1, hqQ⟩, hqk⟩, ⟨hbq, hcop⟩, hsk⟩ := hp
  obtain ⟨⟨⟨hq1', hqQ'⟩, hqk'⟩, ⟨hbq', hcop'⟩, hsk'⟩ := hp'
  simp only at hq1 hqQ hqk hbq hcop hsk hq1' hqQ' hqk' hbq' hcop' hsk'
  simp only [familyPoint]
  set x : ℝ := (b : ℝ) / q - (s : ℝ) / k - ((b' : ℝ) / q' - (s' : ℝ) / k) with hx
  set z : ℤ := round x with hz
  set m : ℤ := ((b : ℤ) * q' - b' * q) * k - ((s : ℤ) - s') * q * q' - z * q * q' * k with hm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : m ≠ 0 := by
    intro h0
    have cqk : IsCoprime (q : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hqk
    have cqk' : IsCoprime (q' : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hqk'
    have cqb : IsCoprime (q : ℤ) (b : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).symm
    have cqb' : IsCoprime (q' : ℤ) (b' : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop').symm
    -- `q ∣ q'`
    have h1 : (q : ℤ) ∣ (q' : ℤ) * ((b : ℤ) * k) :=
      ⟨(b' : ℤ) * k + ((s : ℤ) - s') * q' + z * q' * k, by linear_combination h0⟩
    have d1 : q ∣ q' := Int.natCast_dvd_natCast.1 ((cqb.mul_right cqk).dvd_of_dvd_mul_right h1)
    -- `q' ∣ q`
    have h2 : (q' : ℤ) ∣ (q : ℤ) * ((b' : ℤ) * k) :=
      ⟨(b : ℤ) * k - ((s : ℤ) - s') * q - z * q * k, by linear_combination -h0⟩
    have d2 : q' ∣ q :=
      Int.natCast_dvd_natCast.1 ((cqb'.mul_right cqk').dvd_of_dvd_mul_right h2)
    have hqq : q = q' := Nat.dvd_antisymm d1 d2
    subst hqq
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq1
    have h0' : ((b : ℤ) - b') * k = q * (((s : ℤ) - s') + z * k) := by
      have : (q : ℤ) * (((b : ℤ) - b') * k - ((s : ℤ) - s') * q - z * q * k) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.1 this with h | h
      · omega
      · linear_combination h
    have h3 : (q : ℤ) ∣ ((b : ℤ) - b') * k := ⟨_, h0'⟩
    have h4 : (q : ℤ) ∣ (b : ℤ) - b' := cqk.dvd_of_dvd_mul_right h3
    have h5 : |(b : ℤ) - b'| < q := by rw [abs_lt]; constructor <;> omega
    have hbb : (b : ℤ) - b' = 0 := Int.eq_zero_of_abs_lt_dvd h4 h5
    rw [hbb, zero_mul] at h0'
    have h6 : ((s : ℤ) - s') + z * k = 0 := by
      rcases mul_eq_zero.1 h0'.symm with h | h
      · omega
      · exact h
    have h7 : (k : ℤ) ∣ (s : ℤ) - s' := ⟨-z, by linear_combination h6⟩
    have h8 : |(s : ℤ) - s'| < k := by rw [abs_lt]; constructor <;> omega
    have hss : (s : ℤ) - s' = 0 := Int.eq_zero_of_abs_lt_dvd h7 h8
    have hb : b = b' := by omega
    have hs : s = s' := by omega
    subst hb hs
    exact hne rfl
  have hxz : x - z = (m : ℝ) / ((q : ℝ) * q' * k) := by
    rw [hx, hm]; push_cast; field_simp; ring
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  rw [distInt, hxz, abs_div, abs_of_pos (show (0 : ℝ) < q * q' * k by positivity)]
  have hqq' : (q : ℝ) * q' * k ≤ (Q : ℝ) ^ 2 * k := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    have : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hk0.le
  calc 1 / ((Q : ℝ) ^ 2 * k) ≤ 1 / ((q : ℝ) * q' * k) :=
        one_div_le_one_div_of_le (by positivity) hqq'
    _ ≤ |(m : ℝ)| / ((q : ℝ) * q' * k) := by gcongr
