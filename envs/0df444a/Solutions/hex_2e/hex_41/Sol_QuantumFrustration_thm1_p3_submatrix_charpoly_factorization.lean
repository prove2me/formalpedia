-- Prove2me | solution 1 for QuantumFrustration.thm1_p3_submatrix_charpoly_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:35:20.03592+00:00
-- url     : https://prove2.me/submissions/cf8e48a6-c687-4f81-a19b-d8de71c91039

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem solution (n lam : Int) :
    (n - 2 - lam) * ((n - 1 - lam) * (n - 2 - lam) - 2) =
    (n - 2 - lam) * ((lam - (n - 3)) * (lam - n)) := by
  have hinner : (n - 1 - lam) * (n - 2 - lam) - 2 = (lam - (n - 3)) * (lam - n) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : n * lam = lam * n := Int.mul_comm n lam
    omega
  rw [hinner]
