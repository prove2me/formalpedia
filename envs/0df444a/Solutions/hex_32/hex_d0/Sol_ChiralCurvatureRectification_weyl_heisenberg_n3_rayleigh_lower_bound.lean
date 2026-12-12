-- Prove2me | solution 1 for ChiralCurvatureRectification.weyl_heisenberg_n3_rayleigh_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:56:08.34136+00:00
-- url     : https://prove2.me/submissions/48ba4eb9-269f-43c3-9833-bf8f40d9952a

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution :
    vecNormSq8 vRayleigh = 61 ∧
    quadForm8 mInt vRayleigh = ⟨443328, 0⟩ ∧
    443328 * 305 = 18472 * (120 * 61) := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
