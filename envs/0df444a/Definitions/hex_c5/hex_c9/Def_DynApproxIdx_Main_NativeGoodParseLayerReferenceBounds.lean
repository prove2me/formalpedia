-- Prove2me | Definitions.hex_c5.hex_c9.Def_DynApproxIdx_Main_NativeGoodParseLayerReferenceBounds
-- name    : DynApproxIdx_Main_NativeGoodParseLayerReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:49:03.026279+00:00
-- url     : https://prove2.me/theorems/c5c9736f-8dff-51c8-8b56-5d089b2af2d5
-- title:
--   A concrete emitted edit layer advances the global reference bound
-- statement:
--   A parse level whose old identifiers lie in the incoming global vocabulary remains valid after an emitted edit when the patch appends to that vocabulary, the replacement rows are those emitted by the patch, and the repaired result is their splice into the old table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeGoodParseLayerReferenceBounds
open NativeParseLevelsReferenceBounds NativeExecuteEditLayer NativeFinishEditPatch
open NativeReplacementTree MeasuredSequence OrderedNameTable

/-- A successful emission preserves the per-level global-vocabulary reference invariant when
the concrete runtime result is the splice of the old table with the emitted replacement rows. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H : ℕ) (xs : ℕ → OrderedNameTable.Table)
    (p : NativeExecuteEditLayer.Plan) (b : NativeFinishEditPatch.RelayData)
    (wo wn root : ℕ) (s d : DynBrooks.Config bits),
    Holds H xs p.vocabulary →
    p.current.pass < H →
    p.current.original = xs p.current.pass →
    Sound orderOps p.current.original →
    p.current.rows = NativeReplacementTree.namedRows b.newTable b.newRows →
    p.current.result = splice orderOps p.current.original p.current.cut p.current.remove
      (build p.current.widths p.current.sides p.current.rows) →
    Emitted p b wo wn root s d →
    Holds H (Function.update xs p.current.pass p.current.result) b.L''

end DynApproxIdx.Main.NativeGoodParseLayerReferenceBounds


