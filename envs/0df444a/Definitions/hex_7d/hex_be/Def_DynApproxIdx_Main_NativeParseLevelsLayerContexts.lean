-- Prove2me | Definitions.hex_7d.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsLayerContexts
-- name    : DynApproxIdx_Main_NativeParseLevelsLayerContexts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:18:22.358811+00:00
-- url     : https://prove2.me/theorems/7dbeecf7-04da-5bd0-8582-bcbe846674e0
-- title:
--   Persistent parse-image faithfulness through an edit layer
-- statement:
--   If a layer plan is aligned with a stored parse level and its vocabulary, then an emitted patch whose new rows match the plan transfers the image's faithful contexts to every node of the updated measured dictionary. The final vocabulary may extend the stored one, provided the emitted rows, splice target, widths, and sampled side flags agree.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; persistence of faithful parse contexts under a scheduled edit layer.

import Definitions.hex_6e.hex_02.Def_DynApproxIdx_Main_NativeFaithfulLayerUpdateContextsExtended
import Definitions.hex_4a.hex_2d.Def_DynApproxIdx_Main_NativeParseLevelsVocabularyFaithful

namespace DynApproxIdx.Main.NativeParseLevelsLayerContexts
open DynBrooks RangeTree.RAM FixedScaleController NativeMeasuredSplice NativeParseLevels
open NativeFinishEditPatch NativeExecuteEditLayer NativeExecutePatchPair NativeFaithfulExtend
open NativeFaithfulEntries NativeReplacementTree NativeFaithfulLayerUpdateContextsExtended NativePatchEmission
open MeasuredSequence NumericParsePass NativeNumericFormation OrderedNameTable

/-- A persistent parse image supplies the old-entry faithfulness needed by the edit-layer splice
once the plan's vocabulary and decoder agree with that image. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (state : NatState)
    (j : ℕ) (L : List ParseSymbol) {bits : ℕ}
    (p : Plan) (b : RelayData) (wo wn root so sn : ℕ) (L0 L1 : List ParseSymbol)
    (s d : Config bits),
    Image ops arenas D H top U rows xs dones decs names state → j < H →
    models (xs j) L → decs j = vocDec L → names j = vocName L →
    p.current.original = xs j → p.decode = decs j → p.name = names j → p.vocabulary = L →
    p.op = ops j → p.op = op p.edges.mode p.edges.side →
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
    ∀ t ∈ splice orderOps p.current.original p.current.cut p.current.remove
        (build p.current.widths p.current.sides p.current.rows),
      PreparedParseContexts.faithful (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'')
        (SignatureArena.encode t)
end DynApproxIdx.Main.NativeParseLevelsLayerContexts


