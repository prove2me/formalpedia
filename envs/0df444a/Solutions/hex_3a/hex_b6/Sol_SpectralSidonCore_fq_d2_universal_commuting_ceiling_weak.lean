-- Prove2me | solution 1 for SpectralSidonCore.fq_d2_universal_commuting_ceiling_weak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:08:59.697673+00:00
-- url     : https://prove2.me/submissions/2e030934-62aa-412c-a88a-9cd41ec6b96d

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution (m q : Nat)
    (h : m * (m - 1) ≤ q * (q + 1)) : m ≤ q + 1 := by
  by_cases hlt : q + 1 < m
  · have hge : q + 2 ≤ m := hlt
    have hge1 : q + 1 ≤ m - 1 := by omega
    have h1 : (q + 2) * (q + 1) ≤ m * (m - 1) := Nat.mul_le_mul hge hge1
    have h2 : q * (q + 1) < (q + 2) * (q + 1) := by
      have : (q + 2) * (q + 1) = q * (q + 1) + 2 * (q + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm]
      omega
    omega
  · omega
