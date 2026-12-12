-- Prove2me | solution 2 for ChiralCurvatureRectification.threeAlpha_eq_fast
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:37:58.950273+00:00
-- url     : https://prove2.me/submissions/b0753848-b182-48cf-bf98-a01c93b17061

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_d7.hex_c3.Thm_ChiralCurvatureRectification_iHWitness_eq_fast

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (a c : Fin 8) : threeAlphaWitness a c = threeAlphaFast a c := by
  unfold threeAlphaWitness threeAlphaFast
  rw [iHWitness_eq_fast]
