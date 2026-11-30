-- Prove2me | solution 1 for N4Code.linCode_hDist_02
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:42.090394+00:00
-- url     : https://prove2.me/submissions/902e06f0-cda0-4fce-9634-98155041334e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_62.hex_dc.Thm_N4Code_hammingDist_row_cast
import Theorems.hex_cc.hex_24.Thm_N4Code_linearCode_hDist_02

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨0, by decide⟩) (row (linCode a b c hsum) ⟨2, by decide⟩) = a + c := by
  change hammingDist (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨0, by decide⟩)
      (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨2, by decide⟩) = a + c
  rw [hammingDist_row_cast hsum]
  exact linearCode_hDist_02 a b c
end N4Code
