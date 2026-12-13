-- Prove2me | Definitions.hex_ba.hex_6b.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankSeparation
-- name    : DynApproxIdx_Main_NativeGoodFallbackPatchBankSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:42:43.787508+00:00
-- url     : https://prove2.me/theorems/ba6bedfd-2cc9-5253-bfb8-fd606e237f41
-- title:
--   Fallback-separated alternating patch bank geometry
-- statement:
--   Choosing the alternating patch-bank base immediately below the fallback width region makes the old bank endpoint precede the new fallback-backed source, for either bank phase and one-token boundary fragments.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the selected-bank address formulas and the fallback frame layout for the dynamic approximate text index.

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeGoodFallbackPatchBankSeparation
open NativeAdvanceEditPatchHeader NativeEnterRejectedMode NativeRunBoundaries

/-- Put the alternating patch banks immediately below the fallback width region. Their old
publication endpoint then lies below every one-fragment fallback-backed new source. -/
def bank (parseU fallbackU : ℕ) := NativeEnterRejectedMode.width fallbackU - 2*parseU

def Spec : Prop :=
  ∀ (parseU fallbackU phase : ℕ) (lower : Edge),
    parseU + 1 ≤ fallbackU → lower.toList.length ≤ 1 →
    oldEnd (bank parseU fallbackU) parseU phase ≤
      NativeEnterRejectedMode.middle fallbackU - 3*lower.toList.length

end DynApproxIdx.Main.NativeGoodFallbackPatchBankSeparation


