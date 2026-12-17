-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a055837
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:30:48.466647+00:00
-- url     : https://prove2.me/submissions/67ad3abf-7b80-4e88-8a00-70417246ad63

import Mathlib
import Definitions.hex_6f.hex_8b.Def_Sublemma_Rem_oeis_a055837

set_option autoImplicit false

open Problem

namespace A055837Sol

open Problem

def U (n : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else (T n k.toNat : ℤ)

theorem U_nat (r c : ℕ) : U r (c : ℤ) = (T r c : ℤ) := by simp [U]

theorem U_rec (m : ℕ) (k : ℤ) : U (m + 2) k = U (m + 1) (k - 1) + U (m + 1) k + U m k := by
  by_cases h : k < 0
  · simp [U, h, show k - 1 < 0 by omega]
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  cases c with
  | zero => simp [U, T]
  | succ c =>
    rw [show ((c + 1 : ℕ) : ℤ) - 1 = c by omega]
    simp only [U_nat]
    simp [T]

theorem RECg (m m1 m2 : ℕ) (a b : ℤ) (h1 : m1 = m + 1) (h2 : m2 = m + 2) (hb : b = a - 1) :
    U m2 a = U m1 b + U m1 a + U m a := by
  subst h1 h2 hb
  exact U_rec m a

theorem initial (r : ℕ) (hr : r ≤ 1) (k : ℤ) : U r k = if k = 0 then 1 else 0 := by
  by_cases h : k < 0
  · simp [U, h, ne_of_lt h]
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  interval_cases r <;> simp [U, T]

theorem U2 (k : ℤ) : U 2 k = if k = 0 then 2 else if k = 1 then 1 else 0 := by
  rw [U_rec 0, initial 1 (by decide), initial 1 (by decide), initial 0 (by decide)]
  split_ifs <;> omega

-- These two identities propagate across rows by the three-term recurrence for U.
def E1P (n : ℕ) : Prop := ∀ (n1 : ℕ) (N k k1 : ℤ), n1 = n + 1 → (n : ℤ) = N → k1 = k + 1 →
  -(N + k) * U n k + (k + 1) * U n k1 + (k - N) * U n1 k + 3 * (k + 1) * U n1 k1 = 0

def E2P (n : ℕ) : Prop := ∀ (n1 : ℕ) (N k k1 : ℤ), n1 = n + 1 → (n : ℤ) = N → k1 = k + 1 →
  (k + N) * (2 * k - N + 3) * U n k + 5 * (k + 1) * (2 * k - N) * U n k1
    + (k - N) * (4 * k - 2 * N + 3) * U n1 k = 0

theorem bases (n : ℕ) (hn : n ≤ 1) : E1P n ∧ E2P n := by
  interval_cases n <;> constructor <;> rintro _ _ k _ rfl rfl rfl <;>
    simp only [Nat.reduceAdd, initial 0 (by decide), initial 1 (by decide), U2,
      Nat.cast_zero, Nat.cast_one] <;>
    rcases (show k < -1 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 1 < k by omega) with h | rfl | rfl | rfl | h <;>
    first | (solve | norm_num) | (split_ifs <;> omega)

theorem E1_step (n : ℕ) (h0 : E1P n) (h1 : E1P (n + 1)) : E1P (n + 2) := by
  intro n1 N k k1 hn1 hN hk
  have hN1 : ((n + 1 : ℕ) : ℤ) = N - 1 := by omega
  have hN0 : ((n : ℕ) : ℤ) = N - 2 := by omega
  have A := h1 (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have B := h1 (n + 2) (N - 1) k k1 (by omega) hN1 hk
  have C := h0 (n + 1) (N - 2) k k1 rfl hN0 hk
  have r1 := RECg n (n + 1) (n + 2) k (k - 1) rfl rfl rfl
  have r2 := RECg n (n + 1) (n + 2) k1 k rfl rfl (by omega)
  have r3 := RECg (n + 1) (n + 2) n1 k (k - 1) rfl (by omega) rfl
  have r4 := RECg (n + 1) (n + 2) n1 k1 k rfl (by omega) (by omega)
  linear_combination A + B + C + (2 - k - N) * r1 + (1 + k) * r2 + (k - N) * r3 + (3 + 3 * k) * r4

theorem E1_both (n : ℕ) : E1P n ∧ E1P (n + 1) := by
  induction n with
  | zero => exact ⟨(bases 0 (by decide)).1, (bases 1 (by decide)).1⟩
  | succ n ih => exact ⟨ih.2, E1_step n ih.1 ih.2⟩

theorem E1_all (n : ℕ) : E1P n := (E1_both n).1

theorem E2_step (n : ℕ) (h0 : E2P n) (h1 : E2P (n + 1)) : E2P (n + 2) := by
  intro n1 N k k1 hn1 hN hk
  have hN1 : ((n + 1 : ℕ) : ℤ) = N - 1 := by omega
  have hN0 : ((n : ℕ) : ℤ) = N - 2 := by omega
  have A := h1 (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have B := h1 (n + 2) (N - 1) k k1 (by omega) hN1 hk
  have C := h0 (n + 1) (N - 2) k k1 rfl hN0 hk
  have r1 := RECg n (n + 1) (n + 2) k (k - 1) rfl rfl rfl
  have r2 := RECg n (n + 1) (n + 2) k1 k rfl rfl (by omega)
  have r3 := RECg (n + 1) (n + 2) n1 k (k - 1) rfl (by omega) rfl
  have e1 := E1_all n (n + 1) (N - 2) k k1 rfl hN0 hk
  have e2 := E1_all (n + 1) (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have e3 := E1_all (n + 1) (n + 2) (N - 1) k k1 (by omega) hN1 hk
  linear_combination A + B + C + (-4 * k + 2 * k ^ 2 + 2 * N + N * k - N ^ 2) * r1
    + (15 + 25 * k + 10 * k ^ 2 - 5 * N - 5 * N * k) * r2
    + (3 * k + 4 * k ^ 2 - 3 * N - 6 * N * k + 2 * N ^ 2) * r3 + 5 * e1 + 2 * e2 - 5 * e3

theorem E2_both (n : ℕ) : E2P n ∧ E2P (n + 1) := by
  induction n with
  | zero => exact ⟨(bases 0 (by decide)).2, (bases 1 (by decide)).2⟩
  | succ n ih => exact ⟨ih.2, E2_step n ih.1 ih.2⟩

theorem E2_all (n : ℕ) : E2P n := (E2_both n).1

theorem diag (n : ℕ) : a n = U (2*n+3) (n : ℤ) := by rw [U_nat]; rfl

end A055837Sol

open A055837Sol

theorem solution : ∀ n : ℕ, 2 ≤ n →
    5 * (n : ℤ) * ((n : ℤ) + 2) * (11 * (n : ℤ) - 4) * a n
      + (-242 * (n : ℤ) ^ 3 - 330 * (n : ℤ) ^ 2 + 29 * (n : ℤ) + 42) * a (n - 1)
      - 3 * (3 * (n : ℤ) - 1) * (11 * (n : ℤ) + 7) * (3 * (n : ℤ) - 2) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, diag,
    show 2 * (m + 2) + 3 = 2 * m + 7 by ring, show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
  push_cast
  have relations (i : ℕ) (k l : ℤ) (hk : l = k + 1) :=
    And.intro (E1_all (2*m+i) _ (2*(m:ℤ)+i) k l rfl (by push_cast; rfl) hk)
      (E2_all (2*m+i) _ (2*(m:ℤ)+i) k l rfl (by push_cast; rfl) hk)
  obtain ⟨h0, h1⟩ := relations 3 m (m+1) rfl
  obtain ⟨_, h2⟩ := relations 4 m (m+1) rfl
  obtain ⟨h3, h4⟩ := relations 4 (m+1) (m+2) (by ring)
  obtain ⟨h5, h6⟩ := relations 5 m (m+1) rfl
  obtain ⟨_, h7⟩ := relations 5 (m+1) (m+2) (by ring)
  obtain ⟨h8, h9⟩ := relations 6 m (m+1) rfl
  obtain ⟨h10, h11⟩ := relations 6 (m+1) (m+2) (by ring)
  -- Combine the two row identities at adjacent points along the diagonal.
  let x : ℤ := m
  apply mul_left_cancel₀ (show 540 + 540*x ≠ 0 by dsimp [x]; positivity)
  linear_combination
      36*(3*x+4)*(3*x+5)*(11*x+29) * (15*h0 + h1)
    - 432*(x+3)*(3*x+5)*(11*x+29) * h2
    + 300*(x+1)*(5*x+12)*(11*x+29) * (10*h3 + h4 + 2*h7)
    - 40*(x+4)*(517*x^2+2804*x+3834) * h5
    - 20*(x+4)*(77*x^2+544*x+864) * h6
    + 25*(x+4)*(x+5)*(11*x+18) * (9*h8 + h9)
    + 45*(x+1)*(x+4)*(11*x+18) * (20*h10 + h11)
