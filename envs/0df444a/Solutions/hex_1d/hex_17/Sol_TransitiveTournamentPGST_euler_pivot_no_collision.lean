-- Prove2me | solution 1 for TransitiveTournamentPGST.euler_pivot_no_collision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:21:10.89479+00:00
-- url     : https://prove2.me/submissions/9c6f0eda-e472-45dd-bc0d-1a76b935050f

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (p e r : Nat) (hp : p ≥ 2) (he : e ≥ 1)
    (hr : r < p ^ (e - 1)) :
    (p * r) % (p ^ e) ≠ (r + p ^ (e - 1)) % (p ^ e) := by
  have hpe : p ^ e = p * p ^ (e - 1) := by
    cases e with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < p ^ (e - 1) := Nat.pow_pos (by omega)
  have hrhs_lt : r + p ^ (e - 1) < p ^ e := by
    rw [hpe]
    have h2 : 2 * p ^ (e - 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_right _ hp
    omega
  have hlhs_lt : p * r < p ^ e := by
    rw [hpe]
    exact Nat.mul_lt_mul_of_pos_left hr (by omega)
  rw [Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt hrhs_lt]
  intro heq
  -- Then (p - 1) * r = p^(e-1), so p | (p-1)*r? Better: p * r = r + p^(e-1)
  -- implies (p - 1) * r = p^(e-1).
  -- If e = 1: r < 1 => r = 0 => 0 = 1, contradiction.
  -- If e >= 2: p | p^(e-1) = (p - 1) * r. Wait: gcd(p, p-1) = 1, so p | r?
  -- Even simpler without prime hypothesis: in p * r = r + p^(e-1),
  -- r = p * r - p^(e-1) = p * (r - p^(e-2))! Wait: just use Nat.Coprime p (p - 1) -> p^(e-1) | r!
  have hmul : (p - 1) * r = p ^ (e - 1) := by
    have hsub : (p - 1) * r + r = p * r := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  have hcop : Nat.Coprime (p - 1) p := by
    unfold Nat.Coprime
    have h1 : p = 1 + (p - 1) := by omega
    conv => lhs; arg 2; rw [h1]
    rw [Nat.gcd_add_self_right, Nat.gcd_one_right]
  have hcop_pow : Nat.Coprime (p - 1) (p ^ (e - 1)) := hcop.pow_right (e - 1)
  have hdvd : p ^ (e - 1) ∣ (p - 1) * r := ⟨1, by omega⟩
  have hdvd_r : p ^ (e - 1) ∣ r := hcop_pow.symm.dvd_of_dvd_mul_left hdvd
  rcases hdvd_r with ⟨k, hk⟩
  cases k with
  | zero =>
    simp at hk
    rw [hk] at hmul
    simp at hmul
    omega
  | succ k' =>
    have hge : p ^ (e - 1) ≤ r := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k')
    omega
