-- Prove2me | solution 1 for QuaternionicChiralZeno.thm14_rank2_axisymmetric_cusp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:55:49.215512+00:00
-- url     : https://prove2.me/submissions/aaa9342b-bb0f-4a98-8ccb-80574429c681

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_f6.hex_1f.Thm_QuaternionicChiralZeno_thm13_rank2_quadratic_reduction

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gp hx hy hz k : Int) :
    let hp2 := hx * hx + hy * hy
    pauliMooreDet gp gp 0 hx hy hz k =
      32 * gp * gp * gp * (gp * k * k - (4 * gp * gp - hp2) * k + gp * (4 * gp * gp - 3 * hp2)) ∧
    (4 * gp * gp - hp2) * (4 * gp * gp - hp2) - 4 * gp * (gp * (4 * gp * gp - 3 * hp2)) =
      hp2 * (hp2 + 4 * gp * gp) := by
  refine ⟨?_, by grind⟩
  rw [thm13_rank2_quadratic_reduction]
  grind
