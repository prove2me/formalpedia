-- Prove2me | solution 2 for QuaternionicChiralZeno.thm29_p3_dist2_hard_zeno_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:59:44.419008+00:00
-- url     : https://prove2.me/submissions/5fef294a-a7e8-4e31-8f67-48233410b458

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (h2 : Int) :
    (15 - 16 * h2) * (15 - 16 * h2) - (16 * h2) * (16 * h2) = 15 * (15 - 32 * h2) := by
  grind
