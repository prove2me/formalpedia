-- Prove2me | solution 1 for DynamicDiameterCore.sqrt3_lt_two_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:39:37.827499+00:00
-- url     : https://prove2.me/submissions/9c41c2ae-997b-4c82-a1fb-d6251438aa94

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem solution (D : Int) (hD : 1 ≤ D) :
    3 * (D * D) < (2 * D) * (2 * D) := by
  have hD2 : 0 < D * D := Int.mul_pos (by omega) (by omega)
  have h4 : (2 * D) * (2 * D) = 4 * (D * D) := by
    calc (2 * D) * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc _ _ _
      _ = 2 * (2 * (D * D)) := by rw [← Int.mul_assoc D 2 D, Int.mul_comm D 2, Int.mul_assoc]
      _ = 4 * (D * D) := by rw [← Int.mul_assoc]; rfl
  rw [h4]; omega
