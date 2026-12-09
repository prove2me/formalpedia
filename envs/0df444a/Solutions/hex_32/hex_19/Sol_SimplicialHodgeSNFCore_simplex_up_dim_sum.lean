-- Prove2me | solution 1 for SimplicialHodgeSNFCore.simplex_up_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:13:39.862149+00:00
-- url     : https://prove2.me/submissions/524534c2-1932-47f8-87f0-6a0af186db4b

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (n d : Nat) (hn : 2 <= n) (hd : 1 <= d) :
    binom (n - 2) (d - 1) + binom (n - 2) d + binom (n - 1) (d - 1) =
      binom n d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  change binom m k + binom m (k + 1) + binom (m + 1) k = binom (m + 2) (k + 1)
  have h1 : binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl
  have h2 : binom (m + 2) (k + 1) = binom (m + 1) k + binom (m + 1) (k + 1) := rfl
  rw [h2, h1, Nat.add_comm]
