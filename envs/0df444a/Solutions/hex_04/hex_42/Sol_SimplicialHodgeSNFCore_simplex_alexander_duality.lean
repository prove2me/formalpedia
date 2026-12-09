-- Prove2me | solution 1 for SimplicialHodgeSNFCore.simplex_alexander_duality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:14:19.212251+00:00
-- url     : https://prove2.me/submissions/a08e7ab8-65ec-4249-9de9-a2372d48c46c

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE
import Theorems.hex_e0.hex_b3.Thm_SimplicialHodgeSNFCore_binom_self

open SimplicialHodgeSNFCore

theorem solution : ∀ m k : Nat, k <= m -> binom m k = binom m (m - k)
  | 0, 0, _ => rfl
  | m + 1, 0, _ => by
    change 1 = binom (m + 1) (m + 1)
    exact (binom_self (m + 1)).symm
  | m + 1, k + 1, hk => by
    by_cases hEq : k + 1 = m + 1
    · rw [hEq]
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      exact binom_self (m + 1)
    · have hlt : k + 1 <= m := by omega
      have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
      rw [hsub]
      change binom m k + binom m (k + 1) = binom m (m - (k + 1)) + binom m (m - (k + 1) + 1)
      have h1 : binom m k = binom m (m - k) := solution m k (by omega)
      have h2 : binom m (k + 1) = binom m (m - (k + 1)) := solution m (k + 1) hlt
      have hmk : m - (k + 1) + 1 = m - k := by omega
      rw [hmk, h1, h2, Nat.add_comm]
