-- Prove2me | Definitions.hex_3c.hex_5d.Def_WSubmissionThreeSumLightBandRawAResources
-- name    : WSubmissionThreeSumLightBandRawAResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:13:26.392656+00:00
-- url     : https://prove2.me/theorems/3c5d1616-2d9f-5dc1-99f5-d35fd6dc62db
-- title:
--   W module Submission.ThreeSum.LightBandRawAResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7c.hex_a7.Def_WSubmissionThreeSumEncodedColorLayout
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact resource formulas for the original-input band and incidence program

These formulas use the existing selected-color layout without changing any
address or procedure. The physical BC, AB, AC owner records and the packed
value, owner, and sorted-position arrays are all included in the extent.
-/

namespace ThreeSum.LightBandRawAResources

open Light EncodedColorLayout

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def cells (W n g : ℕ) : ℕ :=
  LightBandRawAColor.space (tables 0 n) (vals 0 n g) W n g

theorem space_eq (free W n g : ℕ) :
    LightBandRawAColor.space (tables free n) (vals free n g) W n g=free+cells W n g := by
  unfold cells LightBandRawAColor.space LightColorBands.space ColorBandBounds.space
    LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase LightBandRawA.capacity
    vals rec tables ce cv be bv ae av class2 class1 class0 colors
  omega

theorem cells_eq (W n g : ℕ) : cells W n g=
    max (19+14*n+ColorBandBounds.count n g+ColorBandBounds.width n g+W)
      (17+13*n+5*ColorBandBounds.count n g+3*g*ColorBandBounds.count n g) := by
  unfold cells LightBandRawAColor.space LightColorBands.space ColorBandBounds.space
    LightBandRawA.space LightBandRawA.positionBase LightBandRawA.ownerBase LightBandRawA.capacity
    vals rec tables ce cv be bv ae av class2 class1 class0 colors
  congr 1 <;> ring

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

theorem count_le (n g : ℕ) : ColorBandBounds.count n g ≤ 3*n^2 :=
  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (BandPartition.size_le n g) 2)

theorem width_le (n g : ℕ) : ColorBandBounds.width n g ≤ 3*n+1 := by
  have hm := BandPartition.size_le n g
  have hc := clog_le_self (BandPartition.size n g+BandPartition.size n g+BandPartition.size n g+1)
  unfold ColorBandBounds.width LightBandEnumeration.width
  omega

theorem word_le (W n g U : ℕ) :
    LightBandRawAColor.word W n g U ≤ 2^(W+1)+3*n^2+29*n+2*g+9*U+100 := by
  have hm := BandPartition.size_le n g
  have hq := Nat.pow_le_pow_left hm 2
  unfold LightBandRawAColor.word LightColorBands.word ColorBandBounds.word
    LightBandEnumeration.word LightBandRawACatalog.word LightBandCandidates.word
    LightBandRawA.word LightBandEnumeration.count
  nlinarith only [hm,hq]

theorem depth_le (W n g : ℕ) : LightBandRawAColor.depth W n g ≤ W+5*n+21 := by
  have hc := clog_le_self n
  have hw := width_le n g
  unfold LightBandRawAColor.depth LightColorBands.depth ColorBandBounds.depth
  omega

end ThreeSum.LightBandRawAResources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


