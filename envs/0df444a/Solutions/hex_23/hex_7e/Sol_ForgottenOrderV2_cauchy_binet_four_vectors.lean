-- Prove2me | solution 1 for ForgottenOrderV2.cauchy_binet_four_vectors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:33:07.604005+00:00
-- url     : https://prove2.me/submissions/bcaa4d70-f170-4f2a-a923-7e3e78449aaf

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (v1 v2 v3 v4 : Vec3) (r c : Fin 3) :
    let M : Fin 3 → Fin 3 → Int := fun i j =>
      outerEntry v1 v1 i j + outerEntry v2 v2 i j + outerEntry v3 v3 i j + outerEntry v4 v4 i j
    outerEntry (cross v1 v2) (cross v1 v2) r c +
    outerEntry (cross v1 v3) (cross v1 v3) r c +
    outerEntry (cross v1 v4) (cross v1 v4) r c +
    outerEntry (cross v2 v3) (cross v2 v3) r c +
    outerEntry (cross v2 v4) (cross v2 v4) r c +
    outerEntry (cross v3 v4) (cross v3 v4) r c =
    cofEntry M r c := by
  match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [outerEntry, cofEntry, cross]; grind
