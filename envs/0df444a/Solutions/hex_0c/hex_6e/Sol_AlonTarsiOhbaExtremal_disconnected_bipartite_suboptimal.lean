-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.disconnected_bipartite_suboptimal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:49:10.489437+00:00
-- url     : https://prove2.me/submissions/b909e723-8f09-4c28-a3ef-bec85f284683

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_6f.hex_95.Thm_AlonTarsiOhbaExtremal_strict_nonbipartite_gap

open AlonTarsiOhbaExtremal

theorem solution (n n1 n2 : Nat) (hn : 5 ≤ n)
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (hsum : n1 + n2 = n) :
    ((n1 - 2) * (n1 - 2)) / 8 + ((n2 - 2) * (n2 - 2)) / 8 < ((n - 2) * (n - 2)) / 8 := by
  have hsum_le : (n1 - 2) + (n2 - 2) ≤ n - 3 := by omega
  have hsq : (n1 - 2) * (n1 - 2) + (n2 - 2) * (n2 - 2) ≤ ((n1 - 2) + (n2 - 2)) * ((n1 - 2) + (n2 - 2)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hle3 : ((n1 - 2) + (n2 - 2)) * ((n1 - 2) + (n2 - 2)) ≤ (n - 3) * (n - 3) :=
    Nat.mul_le_mul hsum_le hsum_le
  have hstrict := strict_nonbipartite_gap n 3 hn (Nat.le_refl 3)
  omega
