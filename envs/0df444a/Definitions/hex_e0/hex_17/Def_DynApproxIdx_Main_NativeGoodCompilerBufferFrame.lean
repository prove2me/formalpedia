-- Prove2me | Definitions.hex_e0.hex_17.Def_DynApproxIdx_Main_NativeGoodCompilerBufferFrame
-- name    : DynApproxIdx_Main_NativeGoodCompilerBufferFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T01:14:44.298306+00:00
-- url     : https://prove2.me/theorems/e0175b66-8459-57ad-9788-f9208950c5c7
-- title:
--   A parse-level update preserves a disjoint replacement buffer
-- statement:
--   If every cell of a prepared replacement-row buffer lies outside the cells changed by a parse-level compiler, the compiler output retains the same serialized buffer. This transfers a concrete compiler input buffer across a parse-level update under the stated RAM frame conditions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9 (dynamic parse maintenance). This is a RAM frame lemma for carrying replacement rows between consecutive parse levels.

import Definitions.hex_f1.hex_f7.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBuffer

namespace DynApproxIdx.Main.NativeGoodCompilerBufferFrame
open NativeNumericFormation NativeReplacementTree NativeCompiledParseEdit
open DirectoryParseRepair FixedScaleController
open DynBrooks RangeTree.RAM

/-- A parse-level compiler preserves a prepared replacement buffer when every buffer cell
lies outside its changed heap interval and its control/header cells. -/
def Spec : Prop :=
  ∀ (mode : Pass) (a : NativeMeasuredSplice.Arena) (j H D top words : ℕ)
    (row : PassRow) (x : OrderedNameTable.Table) (old done : Finset ℕ)
    (s d : NatState) (q : ℕ) (width : ℕ → ℕ)
    (rs : List NativeReplacementTree.Row),
    DirectoryParseRepair.Output mode a j H D top words row x old done s d →
    (∀ i, i < (NativeReplacementTree.buffer width rs).length →
      128 ≤ q+i ∧ q+i ≠ passCell ∧ q+i ≠ header+8 ∧
      q+i ≠ rowAddress D j ∧ q+i ≠ rowAddress D j+1 ∧
      ¬ NativeCompiledParseEdit.changed a top (top+words) (q+i)) →
    NativeNumericFormation.wordsAt s.mem q (NativeReplacementTree.buffer width rs) →
    NativeNumericFormation.wordsAt d.mem q (NativeReplacementTree.buffer width rs)

end DynApproxIdx.Main.NativeGoodCompilerBufferFrame


