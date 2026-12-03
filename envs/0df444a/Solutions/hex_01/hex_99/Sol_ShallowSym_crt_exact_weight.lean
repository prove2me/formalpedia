-- Prove2me | solution 1 for ShallowSym.crt_exact_weight
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:04:36.347836+00:00
-- url     : https://prove2.me/submissions/b534bedc-cd46-4601-b984-e5209dd7f45d

import Mathlib
import Definitions.hex_39.hex_3d.Def_ShallowSym_weight

open ShallowSym

theorem solution (d : ℕ) (hd : 2 ≤ d) (n t : ℕ) (ht : t ≤ n) (k : Fin (d - 1) → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (k i) (k j)))
    (hk : ∀ i, (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) < (k i : ℝ)) :
    n < ∏ i, k i ∧ ∀ x : Cube n, (∀ i, weight x ≡ t [MOD k i]) ↔ weight x = t := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hdm : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [hdm] at hk
  have hm : (m + 2 - 1) = m + 1 := by omega
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrpow : r ^ (m + 1) = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hprod : n < ∏ i, k i := by
    have hpos : ∀ i, 0 < (k i : ℝ) := fun i => lt_of_le_of_lt hr0 (hk i)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : (0 : ℝ) < ∏ i, (k i : ℝ) := Finset.prod_pos fun i _ => hpos i
      exact_mod_cast this
    · have hrpos : 0 < r := by
        rw [hr]; exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have hne : (Finset.univ : Finset (Fin (m + 2 - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have h := Finset.prod_lt_prod_of_nonempty (f := fun _ => r) (g := fun i => (k i : ℝ))
        (fun i _ => hrpos) (fun i _ => hk i) hne
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm, hrpow] at h
      exact_mod_cast h
  refine ⟨hprod, fun x => ⟨fun h => ?_, fun h i => h ▸ Nat.ModEq.refl _⟩⟩
  have hw : weight x ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i => x i = true))
    simp only [Fintype.card_fin] at this
    exact this
  have hdvd : ((∏ i, k i : ℕ) : ℤ) ∣ (t : ℤ) - weight x := by
    push_cast
    exact Fintype.prod_dvd_of_coprime
      (fun i j hij => Nat.isCoprime_iff_coprime.mpr (hcop hij))
      (fun i => Nat.modEq_iff_dvd.mp (h i))
  have hlt : |(t : ℤ) - weight x| < ((∏ i, k i : ℕ) : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega
