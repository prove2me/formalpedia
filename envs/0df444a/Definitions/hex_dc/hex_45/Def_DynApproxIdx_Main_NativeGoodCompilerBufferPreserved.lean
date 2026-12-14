-- Prove2me | Definitions.hex_dc.hex_45.Def_DynApproxIdx_Main_NativeGoodCompilerBufferPreserved
-- name    : DynApproxIdx_Main_NativeGoodCompilerBufferPreserved
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T01:31:07.609317+00:00
-- url     : https://prove2.me/theorems/dc45bd7d-0030-5c4e-a95a-8b1551806d13
-- title:
--   Replacement buffer survives parse repair
-- statement:
--   A compiler replacement buffer stored beyond the parse-repair scratch area remains available after every physical directory-parse-repair transition under explicit arena and address-separation bounds.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; physical compiler buffer frame and scratch layout

import Definitions.hex_03.hex_d1.Def_DynApproxIdx_Main_NativeGoodCompilerBufferScratchLayout

namespace DynApproxIdx.Main.NativeGoodCompilerBufferPreserved
open NativeNumericFormation NativeReplacementTree NativeCompiledParseEdit
open DirectoryParseRepair FixedScaleController NativeMeasuredSplice
open MeasuredSpliceCompanion DualPatchFringes RangeTree.RAM

/-- A replacement buffer placed beyond the canonical scratch boundary survives a
parse-level compiler update, so the next level can reuse it. -/
def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (D j H top words U q : ℕ)
    (row : PassRow) (x : OrderedNameTable.Table) (old done : Finset ℕ)
    (s d : NatState) (width : ℕ → ℕ)
    (rs : List NativeReplacementTree.Row),
    Enough a → a.limit = U → a.jobs = 67*U → top+words ≤ U →
    base a.C U + 32 ≤ scratch U + 16 → (rowAddress D j)+1 < scratch U →
    scratch U ≤ q →
    DirectoryParseRepair.Output mode a j H D top words row x old done s d →
    NativeNumericFormation.wordsAt s.mem q (NativeReplacementTree.buffer width rs) →
    NativeNumericFormation.wordsAt d.mem q (NativeReplacementTree.buffer width rs)

end DynApproxIdx.Main.NativeGoodCompilerBufferPreserved


