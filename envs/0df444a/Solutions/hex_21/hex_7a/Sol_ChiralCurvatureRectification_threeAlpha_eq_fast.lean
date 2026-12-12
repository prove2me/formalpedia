-- Prove2me | solution 1 for ChiralCurvatureRectification.threeAlpha_eq_fast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:14:40.708371+00:00
-- url     : https://prove2.me/submissions/28ece991-8a4c-4cfc-aa5d-7b5a5f57fac6

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (a c : Fin 8) : threeAlphaWitness a c = threeAlphaFast a c := by
  revert a c
  decide
