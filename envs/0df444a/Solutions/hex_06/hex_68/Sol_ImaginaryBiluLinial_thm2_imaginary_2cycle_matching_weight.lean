-- Prove2me | solution 1 for ImaginaryBiluLinial.thm2_imaginary_2cycle_matching_weight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:28:42.734699+00:00
-- url     : https://prove2.me/submissions/b9cdec91-cd51-4b60-8d3b-7afd2bd27d14

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution (s : Int) (hs : s = 1 ∨ s = -1) :
    ZGauss.mul ⟨-1, 0⟩ (ZGauss.mul ⟨0, -s⟩ ⟨0, s⟩) = ⟨-1, 0⟩ := by
  rcases hs with rfl | rfl <;> decide
