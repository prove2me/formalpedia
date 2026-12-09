-- Prove2me | solution 1 for ProportionalBipartite.propBounds_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:42:48.609461+00:00
-- url     : https://prove2.me/submissions/46652e2b-0fe4-480c-ba6c-f32a6043cb1e

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {eta k : Nat} (hk : 1 ≤ k) (hpos : 1 ≤ eta) (hlt : eta < k) :
    propLower eta k = 0 ∧ propUpper eta k = 1 := by
  unfold propLower propUpper
  have h1 : eta / k = 0 := Nat.div_eq_of_lt hlt
  have h2 : (eta + k - 1) / k = 1 := by
    have hlo : k ≤ eta + k - 1 := by omega
    have hhi : eta + k - 1 < k * 2 := by omega
    have hge1 : 1 ≤ (eta + k - 1) / k := by
      have := Nat.div_le_div_right (c := k) hlo
      rw [Nat.div_self hk] at this
      exact this
    have hlt2 : (eta + k - 1) / k < 2 := div_lt_of_lt_mul_constructive hhi
    omega
  exact ⟨h1, h2⟩
