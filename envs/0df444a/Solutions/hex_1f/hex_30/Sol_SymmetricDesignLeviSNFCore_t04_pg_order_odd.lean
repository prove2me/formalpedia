-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t04_pg_order_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:46:53.513022+00:00
-- url     : https://prove2.me/submissions/2d217267-1ef4-4119-9428-33e89270a089

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (q : Nat) :
    pgOrder q % 2 = 1 := by
  unfold pgOrder
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
  rcases hmod with h0 | h1
  · have hq : q = 2 * (q / 2) := by omega
    rw [hq]
    have ha : (2 * (q / 2)) * (2 * (q / 2)) = 2 * ((q / 2) * (2 * (q / 2))) :=
      Nat.mul_assoc 2 (q / 2) (2 * (q / 2))
    omega
  · have hq : q = 2 * (q / 2) + 1 := by omega
    rw [hq]
    have hx : (2 * (q / 2) + 1) * (2 * (q / 2) + 1)
        = 2 * (2 * (q / 2) * (q / 2) + 2 * (q / 2)) + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have ha : 2 * (q / 2) * (2 * (q / 2)) = 2 * (2 * (q / 2) * (q / 2)) := by
        calc 2 * (q / 2) * (2 * (q / 2))
            = 2 * ((q / 2) * (2 * (q / 2))) := Nat.mul_assoc 2 (q / 2) (2 * (q / 2))
          _ = 2 * (2 * (q / 2) * (q / 2)) := by rw [Nat.mul_comm (q / 2) (2 * (q / 2))]
      omega
    omega
