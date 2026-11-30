-- Prove2me | solution 1 for N4Code.linCode_hDist_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:59.009234+00:00
-- url     : https://prove2.me/submissions/455782b5-e3a2-4f56-abc6-600e00332e2c

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_62.hex_dc.Thm_N4Code_hammingDist_row_cast
import Theorems.hex_15.hex_1d.Thm_N4Code_linearCode_hDist_23

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨2, by decide⟩) (row (linCode a b c hsum) ⟨3, by decide⟩) = b + c := by
  change hammingDist (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨2, by decide⟩)
      (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨3, by decide⟩) = b + c
  rw [hammingDist_row_cast hsum]
  exact linearCode_hDist_23 a b c
end N4Code
