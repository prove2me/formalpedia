-- Prove2me | Definitions.hex_6e.hex_02.Def_DynApproxIdx_Main_NativeFaithfulLayerUpdateContextsExtended
-- name    : DynApproxIdx_Main_NativeFaithfulLayerUpdateContextsExtended
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:10:32.927456+00:00
-- url     : https://prove2.me/theorems/6e029e77-e857-5965-ba22-4b447ff4b8aa
-- title:
--   Layer faithfulness across a vocabulary extension
-- statement:
--   Suppose the original measured dictionary is sound and all its entries are faithful for the vocabulary before the new window is interned, with every original entry ID inside that vocabulary. If the edit layer extends the vocabulary and emits faithful replacement rows exactly matching the plan's installed rows, then the measured splice preserves faithful parse contexts under the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithful parse contexts across an edit-layer vocabulary extension.

import Definitions.hex_e6.hex_f9.Def_DynApproxIdx_Main_NativeFaithfulLayerOutputRows
import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows
import Definitions.hex_a2.hex_80.Def_DynApproxIdx_Main_NativeFaithfulSplice
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeFaithfulLayerUpdateContextsExtended
open DynBrooks RangeTree.RAM NativeFinishEditPatch NativeExecuteEditLayer NativeExecutePatchPair
open NativeFaithfulEntries NativeFaithfulExtend NativeReplacementTree NativeFaithfulSplice
open MeasuredSequence OrderedNameTable NativePatchEmission NumericParsePass NativeNumericFormation

/-- Old entries need only be faithful for the vocabulary before new symbols are interned: their
faithfulness extends to the layer's final vocabulary and combines with the emitted rows. -/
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
      e.2 < b.L'.length ∧ leafOK (op p.edges.mode p.edges.side) (vocDec b.L') (vocName b.L') e) →
    ∀ t ∈ splice orderOps p.current.original p.current.cut p.current.remove
        (build p.current.widths p.current.sides p.current.rows),
      PreparedParseContexts.faithful (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'')
        (SignatureArena.encode t)
end DynApproxIdx.Main.NativeFaithfulLayerUpdateContextsExtended


