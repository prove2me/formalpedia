-- Prove2me | solution 1 for WoodallTropicalFarkas.handshaking_sink_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:49:05.708704+00:00
-- url     : https://prove2.me/submissions/27a0e5dd-a5db-4479-a6e3-3fe5e7bdd0c9

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau nReg rho nSnk : Int)
    (htau : tau >= 1)
    (hhand : tau * nSnk = tau * nReg + (tau + 1) * (tau * rho)) :
    nSnk = (nReg + tau * rho) + rho := by
  have h1 : tau * ((nReg + tau * rho) + rho) = tau * nReg + (tau + 1) * (tau * rho) := by
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.one_mul]
    omega
  have h2 : tau * nSnk = tau * ((nReg + tau * rho) + rho) := by omega
  have h3 : tau * (nSnk - ((nReg + tau * rho) + rho)) = 0 := by
    rw [Int.mul_sub]; omega
  cases Int.mul_eq_zero.mp h3 with
  | inl hz => omega
  | inr hdiff => omega
