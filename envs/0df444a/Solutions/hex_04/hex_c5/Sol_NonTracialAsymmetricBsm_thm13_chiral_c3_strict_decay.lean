-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm13_chiral_c3_strict_decay
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:21:30.409773+00:00
-- url     : https://prove2.me/submissions/a89ccc6f-ed14-4ab8-a3c6-68e1f64c509d

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    let trNum := 3 * D + 5 * u
    let detNum := 3 * (2 * D - u)
    0 < trNum ∧ 0 < detNum ∧
    -- Discriminant of (12*u*D)*lambda^2 - 2*D*trNum*lambda + 9*u^2*... cleared:
    -- tr^2 - 4*det = ((3D+5u)^2 * D - 108 * u^2 * (2D - u)) / (36 u^2 D) > 0!
    0 < (3 * D + 5 * u) * (3 * D + 5 * u) * D - 108 * u * u * (2 * D - u) ∧
    -- Strict monotonicity bound: at u < D/4, f(7/12) = (7/12)^2 - (7/12)*tr + det < 0!
    -- Cleared by 144*u*D: 49*u*D - 14*D*(3*D+5*u) + 108*u*(2*D-u) = -(D - 4*u)*(42*D - 27*u) <= 0!
    49 * u * D - 14 * D * (3 * D + 5 * u) + 108 * u * (2 * D - u) =
      -(D - 4 * u) * (42 * D - 27 * u) := by
  have hD : 0 < D := by omega
  have h1 : 0 < 3 * D + 5 * u := by omega
  have h2 : 0 < 3 * (2 * D - u) := by omega
  -- Prove discriminant > 0 by substituting D = 4*u + r (r >= 0)!
  have hdisc_rew :
      (3 * D + 5 * u) * (3 * D + 5 * u) * D - 108 * u * u * (2 * D - u) =
      (D - 4 * u) * (9 * ((D - 4 * u) * (D - 4 * u)) + 138 * ((D - 4 * u) * u) + 481 * (u * u))
      + 400 * ((u * u) * u) := by grind
  have hr : 0 ≤ D - 4 * u := by omega
  have hr2 : 0 ≤ (D - 4 * u) * (D - 4 * u) := int_sq_nonneg (D - 4 * u)
  have hru : 0 ≤ (D - 4 * u) * u := int_mul_nonneg hr (by omega)
  have hu2 : 0 < u * u := int_mul_pos hu hu
  have hu3 : 0 < (u * u) * u := int_mul_pos hu2 hu
  have hbr : 0 ≤ 9 * ((D - 4 * u) * (D - 4 * u)) + 138 * ((D - 4 * u) * u) + 481 * (u * u) := by omega
  have hprod : 0 ≤ (D - 4 * u) * (9 * ((D - 4 * u) * (D - 4 * u)) + 138 * ((D - 4 * u) * u) + 481 * (u * u)) :=
    int_mul_nonneg hr hbr
  refine ⟨h1, h2, by omega, by grind⟩
