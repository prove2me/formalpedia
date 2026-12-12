-- Prove2me | Definitions.hex_0d.hex_8c.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor
-- name    : DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:16:09.593047+00:00
-- url     : https://prove2.me/theorems/0d8c33d1-f9ee-5080-ae03-fcd17ab747e1
-- title:
--   The fallback arena places prepared patch sources beyond parser scratch and table writes
-- statement:
--   When the fallback arena scale exceeds the parser scale by one unit, the prepared source span begins beyond the parser's reserved scratch band. For a one-fragment left context, this source also lies above the entire updated parse table and beyond the patch loader's reserved control cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_e2.hex_1e.Def_DynApproxIdx_Main_NativeGoodPreparedBufferSeparation

namespace DynApproxIdx.Main.NativeGoodPreparedNewSourceFloor
open NativeGoodPreparedBufferSeparation DualPatchFringes NativeEnterRejectedMode
open NativeRunBoundaries

/-- A one-fragment context keeps the prepared source for an edit above the parser's reserved
scratch and every updated parse-table cell, when the fallback arena is one scale unit larger. -/
def sourceBase (fallbackU : ℕ) (lower : Edge) : ℕ :=
  NativeEnterRejectedMode.middle fallbackU - 3 * lower.toList.length

def Spec : Prop :=
  ∀ (parseU fallbackU top words : ℕ) (lower : Edge),
    parseU + 1 ≤ fallbackU → 2 ≤ parseU → lower.toList.length ≤ 1 →
    top + words ≤ parseU →
    DualPatchFringes.scratch parseU + 67 ≤ sourceBase fallbackU lower ∧
    top + words ≤ sourceBase fallbackU lower ∧
    157 < sourceBase fallbackU lower

end DynApproxIdx.Main.NativeGoodPreparedNewSourceFloor


