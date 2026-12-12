-- Prove2me | solution 1 for ChiralCurvatureRectification.poly_cube_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:17:47.441941+00:00
-- url     : https://prove2.me/submissions/eaba6b77-1bf7-4309-9ca1-44b16d848409

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (a : Int) : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
