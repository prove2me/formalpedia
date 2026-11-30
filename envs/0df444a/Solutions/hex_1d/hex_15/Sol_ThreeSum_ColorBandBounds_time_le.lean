-- Prove2me | solution 1 for ThreeSum.ColorBandBounds.time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:39:03.861811+00:00
-- url     : https://prove2.me/submissions/dd125a0f-c473-4d27-a01b-a66ef11362e6

import Definitions.hex_38.hex_2c.Def_Submission_ThreeSum_BandPreprocessingCorrectness
import Definitions.hex_01.hex_78.Def_Submission_ThreeSum_ColorBandBounds
import Theorems.hex_70.hex_9d.Thm_ThreeSum_ColorBandBounds_count_le
import Theorems.hex_63.hex_1c.Thm_ThreeSum_ColorBandBounds_width_le
import Theorems.hex_5f.hex_9d.Thm_ThreeSum_LightBandEnumeration_time_bound
import Theorems.hex_42.hex_0f.Thm_ThreeSum_LightBandPartition_time_bound
import Definitions.hex_4d.hex_29.Def_WeightedCache3SUM_Alias_2186ec26acc49293
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_e6.hex_54.Thm_ThreeSum_LightNormalize_time_bound
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound
import Theorems.hex_00.hex_1c.Thm_ThreeSum_LightSortedBands_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.ColorBandBounds
open BandPartition
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
namespace ThreeSum.ColorBandBounds
theorem _root_.solution {a b c n g : ℕ} (hlen : a+b+c=n) :
    LightBandPreprocessing.time a b c g ≤ time n g := by
  have ht := LightBandPreprocessing.time_bound a b c g
  have hc := count_le (g := g) hlen
  have hw := width_le (g := g) hlen
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 1000
    (show LightBandEnumeration.count (size a g) (size b g) (size c g)+a+b+c+1 ≤
      count n g+n+1 by omega)) (Nat.add_le_add_right hw 1)
  unfold time
  rw [hlen] at ht
  omega
end ThreeSum.ColorBandBounds
