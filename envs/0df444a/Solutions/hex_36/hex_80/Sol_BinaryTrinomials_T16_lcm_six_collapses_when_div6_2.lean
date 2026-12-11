-- Prove2me | solution 2 for BinaryTrinomials.T16_lcm_six_collapses_when_div6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:14:22.09447+00:00
-- url     : https://prove2.me/submissions/2ed84e6d-f3ed-4e1d-a2c0-e05fde854813

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (o : Nat) (h6 : o % 6 = 0) : Nat.lcm o 6 = o := by
  have hdvd : 6 ∣ o := Nat.dvd_of_mod_eq_zero h6
  have hgcd : Nat.gcd o 6 = 6 := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_eq_left hdvd
  unfold Nat.lcm
  rw [hgcd]
  exact Nat.mul_div_cancel o (by omega)
