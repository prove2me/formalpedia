-- Prove2me | solution 1 for ThreeSum.TernaryCoverFrequency.actual_cover_frequency_poly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:43:07.60268+00:00
-- url     : https://prove2.me/submissions/12a83ced-9223-4796-a350-782c14ae4b61

import Definitions.hex_c1.hex_b1.Def_Submission_ThreeSum_TernaryCoverGoodMaps
import Definitions.hex_eb.hex_65.Def_Submission_ThreeSum_Greedy
import Definitions.hex_27.hex_3b.Def_Submission_ThreeSum_TernaryPartitionCount
import Definitions.hex_4b.hex_0e.Def_Submission_ThreeSum_TernaryCoverFrequency
import Theorems.hex_13.hex_83.Thm_ThreeSum_TernaryCoverFrequency_actual_cover_frequency
import Theorems.hex_44.hex_0b.Thm_ThreeSum_TernaryCoverFrequency_polynomial_frequency_scale

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverFrequency
open Finset TernaryJointType TernaryCoverLocal TernaryLocalParameters
open TernaryCoverGoodMaps
open scoped BigOperators
variable (m p : ℕ) [Fact p.Prime]
namespace ThreeSum.TernaryCoverFrequency
theorem _root_.solution (hp : 4 < p)
    (hlo : (vertices (fixedLength m) (fixedPi m)).card*
      (2^(fixedPi m 1)*3^(fixedPi m 2)) ≤ p^2)
    (hup : p^2 ≤ 16*(vertices (fixedLength m) (fixedPi m)).card*
      (2^(fixedPi m 1)*3^(fixedPi m 2)))
    (B k τ : ℕ) (hτ : 0 < τ)
    (hB : 8*(p+(fieldVertices (fixedLength m) p (fixedAlpha m)).card) ≤ B*p)
    (hguard : 16*p^4*B^2*3^(4*k^2) ≤ τ^k*Fintype.card (ActualEdge m))
    (t : ZMod p × ZMod p) :
    Fintype.card (Weight m p) ≤ frequencyFactor m*
      (univ.filter fun w => Covers m p B τ w t).card :=
  actual_cover_frequency m p hp hlo B k τ (frequencyFactor m) hτ hB hguard
    (polynomial_frequency_scale m p hup) t
end ThreeSum.TernaryCoverFrequency
