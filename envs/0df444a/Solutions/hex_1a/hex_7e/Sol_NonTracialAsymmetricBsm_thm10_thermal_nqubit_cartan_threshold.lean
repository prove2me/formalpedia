-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm10_thermal_nqubit_cartan_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:20:46.327402+00:00
-- url     : https://prove2.me/submissions/689e03ed-0849-4257-b15a-f6c3d1caf91d

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (a b P : Int)
    (hb : a ≤ b) (hP : 2 ≤ P) :
    0 ≤ (P * b - (P - 2) * a) - (P * a - (P - 2) * b) ∧
    (P = 2 → P * a - (P - 2) * b = 2 * a) ∧
    (4 ≤ P → ((P * a - (P - 2) * b < 0) ↔ P * a < (P - 2) * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (P * b - (P - 2) * a) - (P * a - (P - 2) * b) = 2 * (P - 1) * (b - a) := by grind
    rw [hEq]
    exact int_mul_nonneg (by omega) (by omega)
  · intro h2; subst h2; grind
  · intro _; omega
