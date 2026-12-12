-- Prove2me | solution 1 for MatroidHStarCore.lower_term_exponent_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:40:22.309852+00:00
-- url     : https://prove2.me/submissions/cf727495-fe79-442b-a683-ff13d0602cec

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (k r : Nat) (hr : 1 ≤ r) (hrk : r < k) :
    r * (k - r) + r * r = r * k ∧ r * (k - r) < r * k := by
  have h1 : r * (k - r) + r * r = r * k := by
    rw [← Nat.mul_add]
    have : k - r + r = k := by omega
    rw [this]
  have hr2 : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  exact ⟨h1, by omega⟩
