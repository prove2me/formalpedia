-- Prove2me | Definitions.hex_e0.hex_4e.Def_DynApproxIdx_Main_NativeParseLevelsSoundContexts
-- name    : DynApproxIdx_Main_NativeParseLevelsSoundContexts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:54:48.227623+00:00
-- url     : https://prove2.me/theorems/e04e91d4-c9a3-53fc-988f-561e40178424
-- title:
--   Parse-context faithfulness from a sound parse image
-- statement:
--   When a layer plan's source tree is the one stored at its parse level, the all-level soundness invariant supplies the old-tree hypothesis needed to prove faithful contexts after the emitted-row splice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Definitions.hex_7d.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsLayerContexts

namespace DynApproxIdx.Main.NativeParseLevelsSoundContexts
open DynBrooks RangeTree.RAM FixedScaleController NativeMeasuredSplice NativeParseLevels
open NativeFinishEditPatch NativeExecuteEditLayer NativeExecutePatchPair NativeFaithfulExtend
open NativeFaithfulEntries NativeReplacementTree NativeFaithfulLayerUpdateContextsExtended NativePatchEmission
open MeasuredSequence NumericParsePass NativeNumericFormation OrderedNameTable
open NativeParseLevelsSoundAdvance

/-- The soundness family supplies the source-tree soundness needed by the emitted-row context
bridge, whenever a plan is aligned with the tree stored at its pass. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (state : NatState)
    (j : ℕ) (L : List ParseSymbol) {bits : ℕ}
    (p : Plan) (b : RelayData) (wo wn root so sn : ℕ) (L0 L1 : List ParseSymbol)
    (s d : Config bits),
    ImageWithSound ops arenas D H top U rows xs dones decs names state → j < H →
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
    ∀ t ∈ splice orderOps p.current.original p.current.cut p.current.remove
        (build p.current.widths p.current.sides p.current.rows),
      PreparedParseContexts.faithful (op p.edges.mode p.edges.side) (vocDec b.L'') (vocName b.L'')
        (SignatureArena.encode t)
end DynApproxIdx.Main.NativeParseLevelsSoundContexts


