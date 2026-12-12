-- Prove2me | solution 1 for QuaternionicChiralZeno.thm18_k2_finite_window_h_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:57:01.949877+00:00
-- url     : https://prove2.me/submissions/7f71996c-e36d-4bf4-a455-6f508c258195

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution :
    -- Numerator of (2*g+1)^3 - 4*(g-1)^2*(2*g+3)*(9/4) multiplied by 4^3 = 64 for g = gn/4:
    -- Let gn = 4*g, then 4*(gn+2)^3 - 9*(gn-4)^2*(gn+6) has same sign as det_Moore(k=0)!
    let f (gn : Int) : Int := 4 * (gn + 2) * (gn + 2) * (gn + 2) - 9 * (gn - 4) * (gn - 4) * (gn + 6)
    f 1 < 0 ∧ f 4 > 0 ∧ f 16 < 0 := by
  decide
