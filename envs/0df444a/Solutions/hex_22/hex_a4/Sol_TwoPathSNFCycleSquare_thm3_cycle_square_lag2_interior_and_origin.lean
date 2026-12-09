-- Prove2me | solution 1 for TwoPathSNFCycleSquare.thm3_cycle_square_lag2_interior_and_origin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:30:08.115892+00:00
-- url     : https://prove2.me/submissions/9ef9a1fd-b77f-4654-a37a-a50b77648cba

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem solution :
    (∀ n : Nat, n ≥ 6 → delta2C n 0 = 2 ∧ delta2C n 1 = 1) ∧
    (∀ n r : Nat, n ≥ 8 → 2 ≤ r → r + 2 ≤ n / 2 → delta2C n r = 0) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    constructor
    · dsimp only [delta2C, dC2, g2]
      have h0 : 0 % n = 0 := Nat.zero_mod n
      have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
      have h0n : 0 + n - 2 = n - 2 := by omega
      have h02 : 0 + 2 = 2 := rfl
      rw [h0n, h02]
      have hn2 : (n - 2) % n = n - 2 := Nat.mod_eq_of_lt (by omega)
      rw [h0, h2, hn2, h0, h2, hn2]
      have a1 : 2 ≤ n - 2 := by omega
      have a2 : 0 ≤ n - 0 := by omega
      have a3 : ¬ (n - 2 ≤ n - (n - 2)) := by omega
      simp only [a1, a2, a3, ↓reduceIte]
      omega
    · dsimp only [delta2C, dC2, g2]
      have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h13 : 1 + 2 = 3 := rfl
      have h1n : 1 + n - 2 = n - 1 := by omega
      rw [h13, h1n]
      have h3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
      have hn1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h3, hn1, h1, h3, hn1]
      have a1 : 3 ≤ n - 3 := by omega
      have a2 : 1 ≤ n - 1 := by omega
      have a3 : ¬ (n - 1 ≤ n - (n - 1)) := by omega
      simp only [a1, a2, a3, ↓reduceIte]
      omega
  · intro n r hn hr1 hr2
    dsimp only [delta2C, dC2, g2]
    have h0 : r % n = r := Nat.mod_eq_of_lt (by omega)
    have hp : (r + 2) % n = r + 2 := Nat.mod_eq_of_lt (by omega)
    have hm : (r + n - 2) % n = r - 2 := by
      have : r + n - 2 = (r - 2) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h0, hp, hm]
    have hmm : (r - 2) % n = r - 2 := Nat.mod_eq_of_lt (by omega)
    rw [h0, hp, hmm]
    have a0 : r ≤ n - r := by omega
    have ap : r + 2 ≤ n - (r + 2) := by omega
    have am : r - 2 ≤ n - (r - 2) := by omega
    simp only [a0, ap, am, ↓reduceIte]
    omega
