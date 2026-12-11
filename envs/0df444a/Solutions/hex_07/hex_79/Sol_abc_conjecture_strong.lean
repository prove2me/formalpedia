-- Prove2me | solution 1 for abc_conjecture_strong
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T05:27:10.171416+00:00
-- url     : https://prove2.me/submissions/622fdf46-64f8-47e3-8d9f-f766c37127c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_88.hex_86.Thm_AbcInequalityRationals_statement_v2

open scoped BigOperators

namespace StrongAbcOfExplicit

noncomputable def radR (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (p : ℝ)

private lemma radR_pos (n : ℕ) : 0 < radR n := by
  unfold radR
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp (by simpa using hp)).1.pos

private lemma one_le_radR (n : ℕ) : (1 : ℝ) ≤ radR n := by
  unfold radR
  rw [← (show ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) by simp)]
  exact_mod_cast (show 1 ≤ ∏ p ∈ n.primeFactors, p from by
    apply Finset.one_le_prod
    intro p hp
    exact (Nat.mem_primeFactors.mp (by simpa using hp)).1.one_le)

private lemma tower_succ_pos (h x : ℕ) : 0 < Common.AbcStatement.tower (h + 1) x := by
  rw [Common.AbcStatement.tower]
  exact Nat.pow_pos (by norm_num : 0 < 2)

theorem strong_abc_of_explicit (eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ,
        0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (radR (a * b * c)) ^ (1 + eps) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
  let delta : ℝ := 1 / (n + 1 : ℝ)
  have hde : delta < eps := by simpa [delta] using hn
  let K0 : ℝ := (Common.AbcStatement.tower 3 (12 * n + 90) : ℕ)
  have hK0 : 0 < K0 := by
    dsimp [K0]
    exact_mod_cast tower_succ_pos 2 (12 * n + 90)
  refine ⟨2 * K0, by positivity, ?_⟩
  intro a b c ha hb hc hab hbc hac hsum
  have habc := AbcInequalityRationals.statement_v2 n
  have hle := habc a b c ha hb hab hsum
  have hrad_cast :
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) = radR (a * b * c) := by
    simp [AbcInequalityRationals.AbcStatement.naturalRadical, radR]
  rw [hrad_cast] at hle
  have hone : (1 : ℝ) ≤ radR (a * b * c) := one_le_radR (a * b * c)
  have hexp : 1 + delta ≤ 1 + eps := by linarith
  have hpowle : (radR (a * b * c)) ^ (1 + delta) ≤ (radR (a * b * c)) ^ (1 + eps) :=
    Real.rpow_le_rpow_of_exponent_le hone hexp
  have hle' : (c : ℝ) ≤ K0 * (radR (a * b * c)) ^ (1 + eps) := by
    exact le_trans hle (mul_le_mul_of_nonneg_left hpowle (le_of_lt hK0))
  have hradpos : 0 < radR (a * b * c) := radR_pos (a * b * c)
  have hpowpos : 0 < (radR (a * b * c)) ^ (1 + eps) := Real.rpow_pos_of_pos hradpos _
  have hpos : 0 < K0 * (radR (a * b * c)) ^ (1 + eps) := mul_pos hK0 hpowpos
  exact lt_of_le_of_lt hle' (by nlinarith)

end StrongAbcOfExplicit

open StrongAbcOfExplicit

theorem solution (eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ,
        0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (radR (a * b * c)) ^ (1 + eps) := by
  exact strong_abc_of_explicit eps heps
