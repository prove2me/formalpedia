-- Prove2me | solution 1 for MlDsaRing.polyNorm_negMul
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:07:27.559162+00:00
-- url     : https://prove2.me/submissions/0d4e0dc9-de03-4036-81d5-b6cc78e5950d

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

private theorem negMul_bound_aux {n : ℕ} [NeZero n] (τ η : ℕ) (c s : Fin n → ℤ)
    (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (hw : MlDsaRing.weight c ≤ τ)
    (hs : ∀ j, |s j| ≤ (η : ℤ)) (k : Fin n) :
    |MlDsaRing.negMul c s k| ≤ ((τ * η : ℕ) : ℤ) := by
  unfold MlDsaRing.negMul
  have key : ∀ i : Fin n, |(if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)| ≤
      if c i ≠ 0 then (η : ℤ) else 0 := by
    intro i
    have hsgn : |(if i ≤ k then (1 : ℤ) else -1)| = 1 := by split_ifs <;> simp
    rw [abs_mul, abs_mul, hsgn, one_mul]
    by_cases h : c i = 0
    · simp [h]
    · have h1 : |c i| = 1 := by
        rcases hc i with h0 | h1 | h2
        · exact absurd h0 h
        · simp [h1]
        · simp [h2]
      rw [if_pos h, h1, one_mul]
      exact hs _
  calc |∑ i : Fin n, (if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)|
      ≤ ∑ i : Fin n, |(if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (if c i ≠ 0 then (η : ℤ) else 0) := Finset.sum_le_sum (fun i _ => key i)
    _ = (MlDsaRing.weight c : ℤ) * η := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ((τ * η : ℕ) : ℤ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)

private theorem modPM_of_small (q : ℕ) (B : ℕ) (hB : 2 * B < q) (x : ℤ) (hx : |x| ≤ (B : ℤ)) :
    MlDsaRound.modPM x q = x := by
  rw [abs_le] at hx
  obtain ⟨hx1, hx2⟩ := hx
  unfold MlDsaRound.modPM
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  rcases le_or_gt 0 x with h0 | h0
  · have hmod : x % (q : ℤ) = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod, if_pos (by omega)]
  · have hmod : x % (q : ℤ) = x + q := by
      have : x % (q : ℤ) = (x + q) % (q : ℤ) := Int.emod_eq_add_self_emod
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, if_neg (by omega)]
    ring

theorem solution {n : ℕ} [NeZero n] (q τ η : ℕ) (hq : 2 * (τ * η) < q)
    (c s : Fin n → ℤ) (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (hw : MlDsaRing.weight c ≤ τ)
    (hs : ∀ j, |s j| ≤ (η : ℤ)) :
    MlDsaRing.polyNorm q (MlDsaRing.negMul c s) ≤ τ * η := by
  unfold MlDsaRing.polyNorm
  refine Finset.sup_le (fun k _ => ?_)
  have hb := negMul_bound_aux τ η c s hc hw hs k
  unfold MlDsaRing.normQ
  rw [modPM_of_small q (τ * η) hq _ hb]
  have := hb
  zify
  exact_mod_cast this
