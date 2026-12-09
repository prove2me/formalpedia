-- Prove2me | solution 1 for ProportionalBipartite.propBounds_exact_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:42:15.194956+00:00
-- url     : https://prove2.me/submissions/74ff5078-0acd-4f61-b8b2-8c220c16253e

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {k : Nat} (hk : 1 ≤ k) :
    propLower k k = 1 ∧ propUpper k k = 1 := by
  unfold propLower propUpper
  have h1 : k / k = 1 := Nat.div_self hk
  have h2 : (k + k - 1) / k = 1 := by
    have hlo : k ≤ k + k - 1 := by omega
    have hhi : k + k - 1 < k * 2 := by omega
    have hge1 : 1 ≤ (k + k - 1) / k := by
      have := Nat.div_le_div_right (c := k) hlo
      rw [Nat.div_self hk] at this
      exact this
    have hlt2 : (k + k - 1) / k < 2 := div_lt_of_lt_mul_constructive hhi
    omega
  exact ⟨h1, h2⟩
