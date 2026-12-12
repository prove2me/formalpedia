-- Prove2me | Definitions.hex_a6.hex_75.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandard
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrameStandard
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:40:17.25635+00:00
-- url     : https://prove2.me/theorems/a675a7d6-673a-50e8-bda9-1086029c0625
-- title:
--   Standard parse arenas stay below separated fallback allocations
-- statement:
--   For the standard run and pair arenas, assume the parse cursor is bounded by the arena size, the fallback allocation reserves at least one additional arena unit, and the fallback source and inverse regions begin above the parse companion plane. Then every directory and companion cell used by the parse image lies outside the edit-start writes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_98.hex_50.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrame
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrameStandard
open NativeGoodPreparedParseFrame NativeParseLevels NativeMeasuredSplice
open NativeNumericFormation NativeEnterRejectedMode NativeStartEditDirectory
open MeasuredSpliceCompanion (base)

/-- Coordinate bounds for the standard run and pair arenas imply that every protected parse
cell lies below the fallback dictionary, width plane, and edit buffers. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (D parseTop top fwU wb bo bn row rb i : ℕ)
    (e : NativeLetterIngress.Edit) (words : ℕ)
    (arenas : Pass → Arena) (d : RangeTree.RAM.NatState),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    (∀ l, l < H → Enough (arenaAt ops arenas l)) →
    160 ≤ D → 160 ≤ U → parseTop ≤ U → 66 * U + 32 ≤ top →
    U + 1 ≤ fwU → 66 * U + 32 ≤ rb →
    wb = width fwU → bo = middle fwU → bn = middle fwU →
    row = NativeEnterRejectedMode.descriptor fwU →
    Safe R B top wb bo bn row rb i e words D parseTop
      (fun l => arenaAt ops arenas l) H d

end DynApproxIdx.Main.NativeGoodPreparedParseFrameStandard


