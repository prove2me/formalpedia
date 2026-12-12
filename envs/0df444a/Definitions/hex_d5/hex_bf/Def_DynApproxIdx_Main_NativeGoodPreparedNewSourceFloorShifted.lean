-- Prove2me | Definitions.hex_d5.hex_bf.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloorShifted
-- name    : DynApproxIdx_Main_NativeGoodPreparedNewSourceFloorShifted
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:19:41.472088+00:00
-- url     : https://prove2.me/theorems/d5bf8523-588d-5ecc-a462-858cc194c1b8
-- title:
--   The source floor remains valid when a prepared buffer is shifted upward
-- statement:
--   The fixed-scale fallback-to-parser separation continues to hold if a prepared window is moved to any larger address, as in the distinct-window construction that relocates the empty side.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_0d.hex_8c.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor

namespace DynApproxIdx.Main.NativeGoodPreparedNewSourceFloorShifted
open NativeGoodPreparedNewSourceFloor NativeEnterRejectedMode NativeRunBoundaries

def Spec : Prop :=
  ∀ (parseU fallbackU top words middle : ℕ) (lower : Edge),
    parseU + 1 ≤ fallbackU → 2 ≤ parseU → lower.toList.length ≤ 1 →
    top + words ≤ parseU → NativeEnterRejectedMode.middle fallbackU ≤ middle →
    DualPatchFringes.scratch parseU + 67 ≤ middle - 3 * lower.toList.length ∧
    top + words ≤ middle - 3 * lower.toList.length ∧
    157 < middle - 3 * lower.toList.length

end DynApproxIdx.Main.NativeGoodPreparedNewSourceFloorShifted


