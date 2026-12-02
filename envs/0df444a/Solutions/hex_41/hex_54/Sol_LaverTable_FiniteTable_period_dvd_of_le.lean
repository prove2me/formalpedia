-- Prove2me | solution 1 for LaverTable.FiniteTable.period_dvd_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:50:51.235118+00:00
-- url     : https://prove2.me/submissions/ee0fdd59-ff11-4f61-ba2b-64f4e0bb4048

import Definitions.hex_16.hex_57.Def_LaverTable_Period

set_option autoImplicit false

open LaverTable.FiniteTable

theorem solution (family : BinaryFamily) {m n a p q : Nat}
    (hmn : m ≤ n) (hp : (family m).FirstZero a p)
    (hq : (family n).FirstZero a q) : p ∣ q := by
  have hd : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
  have hz : (family m).mul a q = 0 := by
    rw [← (family n).projection (family m) hd, hq.2.1, Nat.zero_mod]
  exact Nat.dvd_of_mod_eq_zero (((family m).firstZero_iff_mod hp q).mp hz)
