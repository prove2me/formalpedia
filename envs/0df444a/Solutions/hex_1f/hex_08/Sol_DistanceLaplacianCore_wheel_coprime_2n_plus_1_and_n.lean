-- Prove2me | solution 1 for DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:58:23.877119+00:00
-- url     : https://prove2.me/submissions/90a6c620-fbd2-4abe-ba42-0ecbdcdbf4a5

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (n : Nat) :
    Nat.gcd (2 * n + 1) n = 1 := by
  have h : (2 * n + 1) % n = if n = 0 then 1 else if n = 1 then 0 else 1 := by
    by_cases h0 : n = 0
    · subst h0; decide
    · by_cases h1 : n = 1
      · subst h1; decide
      · have hmod : (2 * n + 1) % n = 1 := by
          have : 2 * n + 1 = 1 + n * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        simp [h0, h1, hmod]
  by_cases h0 : n = 0
  · subst h0; decide
  · by_cases h1 : n = 1
    · subst h1; decide
    · rw [Nat.gcd_comm, Nat.gcd_rec]
      have hmod : (2 * n + 1) % n = 1 := by
        have : 2 * n + 1 = 1 + n * 2 := by omega
        rw [this, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact Nat.gcd_one_left n
