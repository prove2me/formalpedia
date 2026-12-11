-- Prove2me | Definitions.hex_e6.hex_f9.Def_DynApproxIdx_Main_NativeFaithfulLayerOutputRows
-- name    : DynApproxIdx_Main_NativeFaithfulLayerOutputRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:00:37.920558+00:00
-- url     : https://prove2.me/theorems/e6f935b6-686c-5113-81d0-5f0ef0ac8524
-- title:
--   Faithful replacement rows from edit-layer output
-- statement:
--   The emitted dictionary fields of an edit layer determine faithful replacement rows when the incoming middle window is spelled over the extended vocabulary, its retained boundary IDs match their rows, the splice target is aligned with the right window, and the final vocabulary width and sampled-side maps agree with its parse flags.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of emitted edit-layer replacement rows.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_8b.hex_f4.Def_DynApproxIdx_Main_NativeFaithfulPatchEmissionRows

namespace DynApproxIdx.Main.NativeFaithfulLayerOutputRows
open DynBrooks RangeTree.RAM NativeFinishEditPatch NativeExecuteEditLayer NativeExecutePatchPair NativePatchEmission NativeFaithfulEntries NativeReplacementTree
open NumericParsePass NativeNumericFormation NativeRunBoundaries OrderedNameTable NativeFaithfulExtend

/-- The semantic fields of an executed edit layer certify every new replacement row once its
incoming window spelling, retained edges, and final width and sampled-side planes are aligned. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (b : RelayData) (wo wn root so sn : ℕ) (L0 L1 : List ParseSymbol)
    (s d : Config bits),
    b = p.relay so sn L0 L1 → Emitted p b wo wn root s d →
    spells b.L' p.right.ids p.right.text →
    edgeMatches b.L' p.edges.lower p.edges.left → edgeMatches b.L' p.edges.upper p.edges.right →
    (p.edges.mode = Pass.pairs → ∀ i z, b.L'[i]? = some z → (p.current.sides i = true ↔ z ∈ p.edges.side)) →
    p.patch.new = p.right.target p.edges →
    (∀ i z, b.L''[i]? = some z → p.current.widths i = z.spell.length) →
    (∀ i, i < b.L''.length → (p.current.sides i = true ↔ NativeParseInfo.flag (op p.edges.mode p.edges.side) (vocDec b.L'' i) = 1)) →
    ∀ r ∈ namedRows b.newTable b.newRows,
      leafOK (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'')
        (NativeReplacementTree.entry p.current.widths p.current.sides r)
end DynApproxIdx.Main.NativeFaithfulLayerOutputRows


