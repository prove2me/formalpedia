-- Prove2me | Definitions.hex_b7.hex_57.Def_DynStrings_Supplement_FusionRowPatch
-- name    : DynStrings_Supplement_FusionRowPatch
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T00:47:52.81185+00:00
-- url     : https://prove2.me/theorems/b7577a61-cebe-5cc7-a83e-185ecf3c92b6
-- title:
--   Parallel repair of existing fusion node rows
-- statement:
--   The program masks out care tests at and below a pivot, then matches the higher prefix in parallel. The result marks which old rows need an extra care bit and, when the old branch direction is one, a branch bit.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup

namespace DynStrings.Supplement.FusionTrie

open FusionFields

noncomputable def rowCare (keys : Finset ℕ) (key i : ℕ) : Bool :=
  @decide (Cares keys key i) (Classical.propDecidable _)

noncomputable def rowBranch (keys : Finset ℕ) (key i : ℕ) : Bool :=
  rowCare keys key i && key.testBit i

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

/-- Filter out care tests below the supplied cutoff, compute the packed
guard flags, and shift the flags into the update column. -/
def markPrefixRows : Program :=
  [.const 8 1, .bin .shl 9 8 5, .bin .sub 9 9 8, .bin .mul 9 9 3,
   .bin .and 9 2 9, .bin .xor 2 2 9] ++ matchRowsBody ++
   [.bin .shr 0 6 7, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

def applyPrefixMask : Program :=
  [.bin .xor 2 10 0, .bin .mul 0 11 0, .bin .xor 1 1 0, .halt]

def patchExistingRows : Program := linkSequence 12 0 [markPrefixRows, applyPrefixMask] ++ [.halt]

end DynStrings.Supplement.FusionTrie


