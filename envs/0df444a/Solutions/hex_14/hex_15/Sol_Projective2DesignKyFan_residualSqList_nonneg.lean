-- Prove2me | solution 1 for Projective2DesignKyFan.residualSqList_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:30:36.248523+00:00
-- url     : https://prove2.me/submissions/a9e86ea6-663c-4891-b3cc-e80d6860d195

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP
import Theorems.hex_80.hex_e3.Thm_Projective2DesignKyFan_int_sq_nonneg

open Projective2DesignKyFan

theorem solution (k S0 V1 : Int) :
    ∀ cs fs : List Int, 0 ≤ residualSqList k S0 V1 cs fs
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | c :: cs, f :: fs => by
      unfold residualSqList
      have hsq := int_sq_nonneg (k - S0 * c - k * V1 * f)
      have ih := solution k S0 V1 cs fs
      omega
