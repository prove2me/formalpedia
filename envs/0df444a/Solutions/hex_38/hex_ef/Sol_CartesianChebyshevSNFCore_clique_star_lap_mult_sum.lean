-- Prove2me | solution 1 for CartesianChebyshevSNFCore.clique_star_lap_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:37:34.862773+00:00
-- url     : https://prove2.me/submissions/b7c6249e-5e13-49b2-8c9e-133ed0be4dac

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a m : Nat) (ha : 2 <= a) (hm : 3 <= m) :
    (2 * a + m - 3) + (m - 3) * (a - 1) + 1 + (a - 2) + 1 = m * a := by
  have hma : (m - 3) * a = (m - 3) * (a - 1) + (m - 3) := by
    have h1 : a = (a - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.mul_add, Nat.mul_one]
  have hm3 : m * a = (m - 3) * a + 3 * a := by
    have h1 : m = (m - 3) + 3 := by omega
    conv => lhs; rw [h1]
    rw [Nat.add_mul]
  omega
