-- Prove2me | Definitions.hex_30.hex_77.Def_DynApproxIdx_Main_NativeDualPatchFringeStable
-- name    : DynApproxIdx_Main_NativeDualPatchFringeStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:01:08.508576+00:00
-- url     : https://prove2.me/theorems/30771427-9a58-5f03-94c3-e361257d6d23
-- title:
--   Dual-fringe preconditions are stable across a directory scan
-- statement:
--   If an edit layer's parse dictionary, measured arena, edit windows, and sampled fringe cells satisfy the dual-patch precondition, then any later configuration that preserves memory from address 128 onward satisfies the same precondition. This lets a directory scan carry the level's readiness into its selected edit step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeDualPatchFringeStable
open FixedScaleController DirectoryParseRepair DualPatchFringes NativeNumericFormation
open NativeMeasuredSplice OrderedNameTable RangeTree.RAM

/-- Edit-window and dictionary-fringe evidence survives a stable directory scan. The stable
relation fixes every address in the persistent parse and buffer region. -/
def Spec : Prop :=
  ∀ {w : ℕ} (p : NativeExecuteEditLayer.Plan) (c d : DynBrooks.Config w),
    160 ≤ p.current.table →
    DirectoryParseRepair.highReady
      (DirectoryParseRepair.minSource p.current.table p.current.layers) p.current.old →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name
      p.current.cut p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    (∀ i, 128 ≤ i → d.mem i = c.mem i) →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name
      p.current.cut p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe d)

end DynApproxIdx.Main.NativeDualPatchFringeStable


