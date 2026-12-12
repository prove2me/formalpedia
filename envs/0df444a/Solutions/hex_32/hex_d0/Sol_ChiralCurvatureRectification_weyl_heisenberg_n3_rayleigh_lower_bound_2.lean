-- Prove2me | solution 2 for ChiralCurvatureRectification.weyl_heisenberg_n3_rayleigh_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:38:32.199382+00:00
-- url     : https://prove2.me/submissions/d2ede15b-09e1-47d9-8cc9-1e1b973b0523

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution :
    vecNormSq8 vRayleigh = 61 ∧
    quadForm8 mInt vRayleigh = ⟨443328, 0⟩ ∧
    443328 * 305 = 18472 * (120 * 61) := by
  decide
