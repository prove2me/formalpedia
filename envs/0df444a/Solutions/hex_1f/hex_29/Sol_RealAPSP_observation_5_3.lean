-- Prove2me | solution 1 for RealAPSP.observation_5_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:01.45591+00:00
-- url     : https://prove2.me/submissions/24749db8-431d-4404-8927-67beb89aa889

import Mathlib
import Definitions.hex_56.hex_e3.Def_RealAPSP_Triangles

open RealAPSP

theorem solution :
    ∀ c₁ : ℝ, 0 < c₁ → ∃ C₀ c : ℝ, 0 < C₀ ∧ 0 < c ∧ ∀ (n : ℕ) (K L : ℝ), 1 ≤ K → 1 ≤ L → C₀ * K ≤ L →
      ∀ (Δ : ℝ) (pop : Marking n) (A B C : Mat ℝ n),
        c₁ * (n : ℝ) ^ 3 / K ≤ approxCount (2 * Δ) A B C →
        (unpopularCount (2 * Δ) pop A B C : ℝ) ≤ 6 * (n : ℝ) ^ 3 / L →
        c * (n : ℝ) ^ 3 / K ≤ popularCount (2 * Δ) pop A B C ∧
        (unpopularCount (2 * Δ) pop A B C : ℝ) ≤ 6 * (n : ℝ) ^ 3 / L := by
  classical
  intro c₁ hc₁
  refine ⟨12 / c₁, c₁ / 2, by positivity, by positivity, ?_⟩
  intro n K L hK hL hscale Δ pop A B C htotal hunpop
  refine ⟨?_, hunpop⟩
  have hsplit : popularCount (2 * Δ) pop A B C + unpopularCount (2 * Δ) pop A B C =
      approxCount (2 * Δ) A B C := by
    simpa only [popularCount, unpopularCount, approxCount, Finset.filter_filter] using
      Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun t : Triple n => IsApproxTri (2 * Δ) A B C t.1 t.2.1 t.2.2)
        (fun t => AllPopular pop t.1 t.2.1 t.2.2)
  have hsmall : (unpopularCount (2 * Δ) pop A B C : ℝ) ≤ c₁ / 2 * (n : ℝ) ^ 3 / K := by
    apply hunpop.trans
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hK)]
    calc
      6 * (n : ℝ) ^ 3 * K = c₁ / 2 * (n : ℝ) ^ 3 * (12 / c₁ * K) := by
        field_simp
        ring
      _ ≤ c₁ / 2 * (n : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_left hscale (by positivity)
  calc
    c₁ / 2 * (n : ℝ) ^ 3 / K = c₁ * (n : ℝ) ^ 3 / K - c₁ / 2 * (n : ℝ) ^ 3 / K := by ring
    _ ≤ (approxCount (2 * Δ) A B C : ℝ) - unpopularCount (2 * Δ) pop A B C :=
      sub_le_sub htotal hsmall
    _ = popularCount (2 * Δ) pop A B C := by rw [← hsplit, Nat.cast_add, add_sub_cancel_right]
