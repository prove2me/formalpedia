-- Prove2me | solution 2 for ChiralCurvatureRectification.poly_cube_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:36:34.389614+00:00
-- url     : https://prove2.me/submissions/db6bae19-1040-4948-a9dd-89373996c98f

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (a : Int) : (2 * a) ^ 3 = 8 * a ^ 3 := by grind
