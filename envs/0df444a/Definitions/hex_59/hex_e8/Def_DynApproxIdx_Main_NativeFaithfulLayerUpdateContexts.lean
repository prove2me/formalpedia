-- Prove2me | Definitions.hex_59.hex_e8.Def_DynApproxIdx_Main_NativeFaithfulLayerUpdateContexts
-- name    : DynApproxIdx_Main_NativeFaithfulLayerUpdateContexts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:05:52.677679+00:00
-- url     : https://prove2.me/theorems/59e8dcbd-4b11-586b-a337-51aeff94459e
-- title:
--   Faithful contexts after an emitted edit-layer splice
-- statement:
--   If an edit layer emits faithful replacement rows that are exactly the rows installed by its measured update, then splicing them into a sound original dictionary whose entries remain faithful under the extended vocabulary preserves faithful parse contexts at every resulting dictionary node.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of the repaired parse dictionary after a word-RAM edit layer.

import Definitions.hex_e6.hex_f9.Def_DynApproxIdx_Main_NativeFaithfulLayerOutputRows
import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows
import Definitions.hex_a2.hex_80.Def_DynApproxIdx_Main_NativeFaithfulSplice

namespace DynApproxIdx.Main.NativeFaithfulLayerUpdateContexts
open DynBrooks RangeTree.RAM NativeFinishEditPatch NativeExecuteEditLayer NativeExecutePatchPair
open NativeFaithfulEntries NativeFaithfulExtend NativeReplacementTree NativeFaithfulSplice
open MeasuredSequence OrderedNameTable NativePatchEmission NumericParsePass NativeNumericFormation

/-- Faithful emitted rows, combined with a faithful original level, make the actual measured
splice's parse contexts faithful under the extended vocabulary. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (b : RelayData) (wo wn root so sn : ℕ) (L0 L1 : List ParseSymbol)
    (s d : Config bits),
    b = p.relay so sn L0 L1 →
    Emitted p b wo wn root s d →
    spells b.L' p.right.ids p.right.text →
    edgeMatches b.L' p.edges.lower p.edges.left →
    edgeMatches b.L' p.edges.upper p.edges.right →
    (p.edges.mode = Pass.pairs → ∀ i z, b.L'[i]? = some z →
      (p.current.sides i = true ↔ z ∈ p.edges.side)) →
    p.patch.new = p.right.target p.edges →
    (∀ i z, b.L''[i]? = some z → p.current.widths i = z.spell.length) →
    (∀ i, i < b.L''.length → (p.current.sides i = true ↔
      NativeParseInfo.flag (op p.edges.mode p.edges.side) (vocDec b.L'' i) = 1)) →
    p.current.rows = namedRows b.newTable b.newRows →
    p.current.mode = p.edges.mode →
    Sound orderOps p.current.original →
    (∀ e ∈ flatten p.current.original,
      leafOK (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'') e) →
    ∀ t ∈ splice orderOps p.current.original p.current.cut p.current.remove
        (build p.current.widths p.current.sides p.current.rows),
      PreparedParseContexts.faithful (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'')
        (SignatureArena.encode t)
end DynApproxIdx.Main.NativeFaithfulLayerUpdateContexts


