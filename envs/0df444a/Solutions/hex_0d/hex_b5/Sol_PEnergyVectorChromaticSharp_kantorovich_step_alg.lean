-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.kantorovich_step_alg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:26:07.999637+00:00
-- url     : https://prove2.me/submissions/d8aa852c-92fa-4ee9-9529-2a8ef4af0834

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (smin smax s P : Int) :
    (smin + smax) * (P * s) - (smin * smax * P + P * s * s) = (smax - s) * (s - smin) * P := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
  have a1 : smin * (P * s) = smin * s * P := by ac_rfl
  have a2 : smax * (P * s) = smax * s * P := by ac_rfl
  have a3 : P * s * s = s * s * P := by ac_rfl
  have a4 : smax * smin * P = smin * smax * P := by ac_rfl
  have a5 : s * smin * P = smin * s * P := by ac_rfl
  rw [a1, a2, a3, a4, a5]; omega
