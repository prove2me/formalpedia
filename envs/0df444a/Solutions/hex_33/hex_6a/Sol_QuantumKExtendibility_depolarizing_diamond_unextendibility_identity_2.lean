-- Prove2me | solution 2 for QuantumKExtendibility.depolarizing_diamond_unextendibility_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:35:41.206628+00:00
-- url     : https://prove2.me/submissions/2c2b5c86-520d-4a19-9a2f-664201dd93c1

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d k P D : Int) :
    (d * (k - 1) * D - P * ((d + 1) * k)) * (d * d - 1) =
      (d + 1) * (d * (d - 1) * (k - 1) * D - k * P * (d * d - 1)) := by
  have hfact : d * d - 1 = (d + 1) * (d - 1) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
  have h1 : d * (k - 1) * D * (d * d - 1) = (d + 1) * (d * (d - 1) * (k - 1) * D) := by
    rw [hfact]; ac_rfl
  have h2 : P * ((d + 1) * k) * (d * d - 1) = (d + 1) * (k * P * (d * d - 1)) := by ac_rfl
  rw [Int.sub_mul, h1, h2, ← Int.mul_sub]
