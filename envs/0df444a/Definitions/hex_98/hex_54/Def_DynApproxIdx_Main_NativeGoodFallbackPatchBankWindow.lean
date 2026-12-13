-- Prove2me | Definitions.hex_98.hex_54.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankWindow
-- name    : DynApproxIdx_Main_NativeGoodFallbackPatchBankWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:47:29.799746+00:00
-- url     : https://prove2.me/theorems/98543587-f6a7-51c9-abb7-43e33fb5a1be
-- title:
--   Fallback-centered patch bank placement
-- statement:
--   A phase-adjusted bank base places the old publication endpoint four words before the fallback middle and the new bank endpoint one parse scale beyond it. This gives both source separation and room for a 9-word-per-row new-side load, provided the narrow patch fits in the parse scale.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the patch bank address formulas and the fallback source layout for the dynamic approximate text index.

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeGoodFallbackPatchBankWindow
open NativeAdvanceEditPatchHeader NativeEnterRejectedMode NativeRunBoundaries

/-- Choose the bank phase so the old endpoint is just before the fallback source and the
new bank has a full parse-scale of capacity beyond it. -/
def bank (parseU fallbackU phase : ℕ) :=
  middle fallbackU - parseU - 4 - 2*parseU*(phase%2)

def Spec : Prop :=
  ∀ (parseU fallbackU phase n : ℕ) (lower : Edge),
    parseU + 1 ≤ fallbackU → lower.toList.length ≤ 1 → 9*n + 4 ≤ parseU →
    oldEnd (bank parseU fallbackU phase) parseU phase ≤
        middle fallbackU - 3*lower.toList.length ∧
    middle fallbackU - 3*lower.toList.length + 9*n ≤
        newEnd (bank parseU fallbackU phase) parseU phase

end DynApproxIdx.Main.NativeGoodFallbackPatchBankWindow


