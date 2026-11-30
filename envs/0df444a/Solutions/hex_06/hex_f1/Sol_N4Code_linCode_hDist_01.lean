-- Prove2me | solution 1 for N4Code.linCode_hDist_01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:31.967705+00:00
-- url     : https://prove2.me/submissions/97a66b28-d04a-4570-9240-d0995774547c

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_62.hex_dc.Thm_N4Code_hammingDist_row_cast
import Theorems.hex_8d.hex_03.Thm_N4Code_linearCode_hDist_01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨0, by decide⟩) (row (linCode a b c hsum) ⟨1, by decide⟩) = b + c := by
  change hammingDist (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨0, by decide⟩)
      (row (cast (congrArg Code hsum) (linearCode a b c)) ⟨1, by decide⟩) = b + c
  rw [hammingDist_row_cast hsum]
  exact linearCode_hDist_01 a b c
end N4Code
