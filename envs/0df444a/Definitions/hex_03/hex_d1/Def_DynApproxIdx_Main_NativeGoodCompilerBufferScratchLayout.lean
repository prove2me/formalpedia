-- Prove2me | Definitions.hex_03.hex_d1.Def_DynApproxIdx_Main_NativeGoodCompilerBufferScratchLayout
-- name    : DynApproxIdx_Main_NativeGoodCompilerBufferScratchLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T01:25:35.994199+00:00
-- url     : https://prove2.me/theorems/03d10c7d-e378-56ee-b8ca-e46fec006aab
-- title:
--   High scratch buffers are disjoint from parse compiler writes
-- statement:
--   Under the canonical arena layout, a replacement buffer placed at or above the high scratch boundary is disjoint from the parse heap update, companion-record interval, job interval, and low controller registers. Thus every cell of that buffer satisfies the disjointness premise needed to preserve it across a parse-level compiler run.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9 (dynamic parse maintenance), together with the fixed-scale RAM layout.

import Definitions.hex_e0.hex_17.Def_DynApproxIdx_Main_NativeGoodCompilerBufferFrame

namespace DynApproxIdx.Main.NativeGoodCompilerBufferScratchLayout
open NativeNumericFormation NativeReplacementTree NativeCompiledParseEdit
open DirectoryParseRepair FixedScaleController NativeMeasuredSplice
open MeasuredSpliceCompanion DualPatchFringes RangeTree.RAM

/-- The high scratch region is disjoint from the parse compiler's heap, companion, job,
register, and directory-row write ranges under the canonical arena layout. -/
def Spec : Prop :=
  ∀ (a : Arena) (D j top words U q : ℕ) (width : ℕ → ℕ)
    (rs : List NativeReplacementTree.Row),
    Enough a → a.limit = U → a.jobs = 67*U → top+words ≤ U →
    base a.C U + 32 ≤ scratch U + 16 → (rowAddress D j)+1 < scratch U →
    scratch U ≤ q →
    ∀ i, i < (NativeReplacementTree.buffer width rs).length →
      128 ≤ q+i ∧ q+i ≠ passCell ∧ q+i ≠ header+8 ∧
      q+i ≠ rowAddress D j ∧ q+i ≠ (rowAddress D j)+1 ∧
      ¬ NativeCompiledParseEdit.changed a top (top+words) (q+i)

end DynApproxIdx.Main.NativeGoodCompilerBufferScratchLayout


