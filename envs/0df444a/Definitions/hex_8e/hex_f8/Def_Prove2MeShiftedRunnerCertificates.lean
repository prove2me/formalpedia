-- Prove2me | Definitions.hex_8e.hex_f8.Def_Prove2MeShiftedRunnerCertificates
-- name    : Prove2MeShiftedRunnerCertificates
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:35:32.258739+00:00
-- url     : https://prove2.me/theorems/8ef82bb8-04c8-5f73-8c6e-9896ba41a665
-- title:
--   Exact shifted Lonely Runner counterexamples for every size 18 through 57 — definitions
-- statement:
--   Distance to the nearest integer is the smaller of the fractional part and one minus the fractional part. Time ranges over all real numbers.
-- source:
--   Zhang, Tight instances of the Lonely Runner Conjecture, Appendix A and its reference [5, Conjecture 1], https://arxiv.org/abs/2608.13599

import Mathlib

namespace Prove2MeShiftedRunnerCertificates

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

end Prove2MeShiftedRunnerCertificates


