-- Prove2me | Definitions.hex_82.hex_8e.Def_V2T21_LamB
-- name    : V2T21_LamB
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T00:30:14.459373+00:00
-- url     : https://prove2.me/theorems/828ee578-be98-5372-b062-05426c6dad01
-- title:
--   V2T21_LamB
-- statement:
--   [H, Ch.5] lamB by trial division + natAbs_cast

import Mathlib
import Definitions.hex_1e.hex_3c.Def_V2T19_LiouvilleCore

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.omega

namespace TernaryGoldbach.Prelim.SmallLiou

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/
def omTD : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, m, d =>
    if m < 2 then some 0
    else if m < d * d then some 1
    else if m % d = 0 then (omTD f (m / d) d).map (· + 1)
    else omTD f m (if d = 2 then 3 else d + 2)

theorem omTD_spec : ∀ (f m d k : ℕ), 2 ≤ d → (d = 2 ∨ d % 2 = 1) →
    (∀ p, p.Prime → p ∣ m → d ≤ p) → omTD f m d = some k → cardFactors m = k := by
  intro f
  induction f with
  | zero => intro m d k _ _ _ h; simp [omTD] at h
  | succ f ih =>
    intro m d k hd hodd hinv h
    rw [omTD] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      interval_cases m <;> simp
    · cases h
      have hm2 : 2 ≤ m := by omega
      have hp : m.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
        have hle := hinv _ hmf (Nat.minFac_dvd m)
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
        omega
      exact cardFactors_apply_prime hp
    · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 h
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨hd, ?_⟩
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hinv _ hmf ((Nat.minFac_dvd d).trans hdm)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        omega
      have hq : m / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega : 0 < d); omega
      have ih' := ih (m / d) d k' hd hodd (fun p hp hpd => hinv p hp (hpd.trans (Nat.div_dvd_of_dvd hdm))) hk'
      rw [← Nat.mul_div_cancel' hdm, cardFactors_mul (by omega) hq, cardFactors_apply_prime hdp, ih']
      ring
    · refine ih m 3 k (by norm_num) (by norm_num) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      omega
    · have h5 : d % 2 = 1 := by
        rcases hodd with h5 | h5
        · exact absurd h5 h4
        · exact h5
      refine ih m (d + 2) k (by omega) (Or.inr (by omega)) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      by_contra hlt
      have hp1 : p = d + 1 := by omega
      have hev : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hev
      omega

/-- `λ(n) = 1` (`true`) or `−1` (`false`), by trial division. -/
def lamB (n : ℕ) : Option Bool := (omTD (n + 1) n 2).map (fun k => k % 2 == 0)

theorem lamB_spec {n : ℕ} (hn : 1 ≤ n) {b : Bool} (h : lamB n = some b) :
    lam n = if b then 1 else -1 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have hΩ := omTD_spec _ n 2 k le_rfl (Or.inl rfl) (fun p hp _ => hp.two_le) hk
  have e : lam n = ((-1 : ℤ) ^ k : ℤ) := by
    rw [lam, intCoe_apply, liouville_apply (by omega), hΩ]
  rw [e]
  rcases Nat.even_or_odd k with he | ho
  · have : k % 2 = 0 := Nat.even_iff.1 he
    simp [this, he.neg_one_pow]
  · have : k % 2 = 1 := Nat.odd_iff.1 ho
    simp [this, ho.neg_one_pow]

theorem lam_eq_or {n : ℕ} (hn : 1 ≤ n) : lam n = 1 ∨ lam n = -1 := by
  rw [lam, intCoe_apply, liouville_apply (by omega)]
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h | h <;> simp [h]


theorem natAbs_cast (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (b : ℝ) ≤ a := by exact_mod_cast h
      linarith)]


end TernaryGoldbach.Prelim.SmallLiou


