-- Prove2me | solution 1 for ElliottHalberstam.level05005_iff_weight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:02.963196+00:00
-- url     : https://prove2.me/submissions/96a34f9e-ff92-4f65-999f-2f6476401bea

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_df.hex_86.Thm_ElliottHalberstam_ehLevel_iff_exceptionalWeight

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution :
    EHLevel (1001 / 2000) ↔ ExceptionalWeightBound referenceLevel (1001 / 2000) :=
  ehLevel_iff_exceptionalWeight (by norm_num [referenceLevel]) (by norm_num)
