-- Prove2me | solution 1 for C89cBilinearRefinement.thm_P_hom_boundary_eq_g_hom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:32:29.978389+00:00
-- url     : https://prove2.me/submissions/392c0da5-ea4e-48ca-a47b-cd3dcbf6e88f

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (r d : Int) :
    P_hom r (d - r) d = g_hom r d := by
  unfold P_hom f0_hom c4_hom c6_hom c8_hom g_hom
  grind
