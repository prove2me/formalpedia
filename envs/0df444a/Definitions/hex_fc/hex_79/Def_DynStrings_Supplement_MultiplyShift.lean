-- Prove2me | Definitions.hex_fc.hex_79.Def_DynStrings_Supplement_MultiplyShift
-- name    : DynStrings_Supplement_MultiplyShift
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T22:58:29.39048+00:00
-- url     : https://prove2.me/theorems/fc7964c6-6ab3-59c8-858f-8c6f599a28b4
-- title:
--   Multiply-shift character routing in the Word-RAM
-- statement:
--   The seed index represents the odd multiplier obtained by doubling it and adding one. The bucket index is given by the leading bits of the truncated word product. The program computes the bucket with an ordinary word multiplication and a right shift.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.5, p. 62, Fact A.5 (Dietzfelbinger et al.). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

namespace DynStrings.Supplement

/-- The index `a` encodes the odd multiplier `2a + 1`. Keep the high
`b` bits of the product of the multiplier and key, truncated to width `w`. -/
def multiplyShiftBucket (w b a x : ℕ) : ℕ :=
  ((2 * a + 1) * x % 2 ^ w) / 2 ^ (w - b)

/-- The key, multiplier, and shift arrive in registers zero, one, and
two. The bucket index is returned in register zero. -/
def multiplyShiftCode : Program := [.bin .mul 3 0 1, .bin .shr 0 3 2, .halt]

end DynStrings.Supplement


