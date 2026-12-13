-- Prove2me | Definitions.hex_82.hex_f1.Def_DynApproxIdx_Main_NativeGoodParseLayerReferenceBoundsFromRows
-- name    : DynApproxIdx_Main_NativeGoodParseLayerReferenceBoundsFromRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:06:43.014564+00:00
-- url     : https://prove2.me/theorems/82f1c256-eadd-5e30-aeae-1ce477f93343
-- title:
--   Parse layer reference bounds from actual bounded rows
-- statement:
--   If the current parse table is indexed within the incoming global vocabulary and every row used by the concrete parse splice is indexed in the appended vocabulary, then after the edit the per-level indexed-reference invariant holds for the entire table family.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeGoodParseLayerReferenceBoundsFromRows
open NativeParseLevelsReferenceBounds NativeExecuteEditLayer NativeFinishEditPatch
open NativeReplacementTree MeasuredSequence OrderedNameTable

/-- The per-level bound advances through a concrete measured splice whenever the scheduled
replacement rows themselves have IDs in the extended global vocabulary. -/
def Spec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → OrderedNameTable.Table) (global global' : List ParseSymbol)
    (p : NativeExecuteEditLayer.Plan),
    Holds H xs global →
    p.current.pass < H →
    p.current.original = xs p.current.pass →
    Sound orderOps p.current.original →
    global <+: global' →
    (∀ r ∈ p.current.rows, r.2 < global'.length) →
    Holds H (Function.update xs p.current.pass p.current.result) global'

end DynApproxIdx.Main.NativeGoodParseLayerReferenceBoundsFromRows


