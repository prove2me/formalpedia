-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n6_monotonicity_rational_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:48:00.165022+00:00
-- url     : https://prove2.me/submissions/142df888-6682-4307-972f-6a0880658ff4

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (x : Nat) (hx : x ≥ 3) :
    5 * 22 < 2 * 8 * 7 ∧
    x * x ≥ 9 ∧
    9 * 143 * 100 > 721 * 140 ∧
    9 * 314 * 3 > 67 * 100 := by
  refine ⟨by omega, Nat.mul_le_mul hx hx, by omega, by omega⟩
