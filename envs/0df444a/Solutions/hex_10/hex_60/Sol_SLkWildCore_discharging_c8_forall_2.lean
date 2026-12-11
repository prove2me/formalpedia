-- Prove2me | solution 2 for SLkWildCore.discharging_c8_forall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:20:41.735126+00:00
-- url     : https://prove2.me/submissions/d941023b-7d48-4e45-86ca-7c31bd367962

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let c : C8Config := ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
      c.orthIndep = true → c.maxIncomingCharge ≤ 8 := by
  decide
