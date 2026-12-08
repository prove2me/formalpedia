-- Prove2me | Definitions.hex_5c.hex_b2.Def_Prove2MeFeldheimWeightedTail
-- name    : Prove2MeFeldheimWeightedTail
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:34:55.726378+00:00
-- url     : https://prove2.me/theorems/5cb2c031-8f19-540b-b156-c7ae3731c6e7
-- title:
--   Feldheim–Feldheim’s unbounded weighted tail ratio — definitions
-- statement:
--   The tail is the real-valued mass of the open interval above the threshold. Independence is the product measure, and the event uses the strict tail of w times the first coordinate plus (1−w) times the second.
-- source:
--   N. D. Feldheim and O. N. Feldheim, Mean and Minimum of Independent Random Variables, Conjecture 1, https://arxiv.org/pdf/1609.03004v3#page=2

import Mathlib

namespace Prove2MeFeldheimWeightedTail

noncomputable def tail (μ : MeasureTheory.Measure ℝ) (t : ℝ) : ℝ :=
  (μ (Set.Ioi t)).toReal

noncomputable def weightedTail (μ ν : MeasureTheory.Measure ℝ) (w t : ℝ) : ℝ :=
  ((μ.prod ν) {p : ℝ × ℝ | t < w*p.1+(1-w)*p.2}).toReal

end Prove2MeFeldheimWeightedTail


