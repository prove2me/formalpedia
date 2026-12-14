-- Prove2me | Definitions.hex_84.hex_40.Def_DynApproxIdx_Main_SplitLedgerImage
-- name    : DynApproxIdx_Main_SplitLedgerImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:23:01.332455+00:00
-- url     : https://prove2.me/theorems/8440edb0-a356-5e86-be65-3fbf1495674e
-- title:
--   Between-operation image of the fixed-scale index: raw live ledger with separate arena-room and cell-growth parameters, plus parse hierarchy and global dictionary
-- statement:
--   The *between-operation state* of a fixed-scale dynamic approximate text index, stated as a
--   predicate on the machine's memory.
--
--   The raw live ledger $\mathsf{GoodLedger}$ records the raw text of the fallback mode — the sticky
--   fallback flag raised, the fallback configuration, the arena cursor, the dictionary root, the raw base
--   tree spelling the current text, the inverse and width planes — together with **two independent
--   resource parameters**: $A$, which reserves arena room for each edit still to come, and $E$, which
--   bounds the number of heap cells a single edit may add. Keeping them apart is what makes the ledger
--   satisfiable, because the room one edit needs and the cells one edit adds are different orders of
--   magnitude.
--
--   Three further predicates layer on top of it. The vocabulary room condition
--   $L + (N - n) + 8 \le U$ keeps space for the names that later edits may intern, where $N - n$ is the
--   number of edits still to come. The counting condition
--   $\mathsf{cellsIn}\,(\mathsf{counted}\ U\ \mathsf{inv}\ M) \le X + nE$ bounds the nonzero heap cells
--   outside the query windows and the operation counter. And the arena-room condition
--   $\mathsf{top} + (N-n)A \le \mathsf{width}\,U$ reserves the arena for those edits.
--
--   On top of the ledger the file builds the full image consumed by the two handlers: the no-letter parse
--   hierarchy with its per-level text semantics, the global name dictionary, the paired and text images,
--   and a frame bound for the empty history. The standard image
--   $\mathsf{uniformImage}$ instantiates the arena as $\mathsf{arenaSize}(\mathsf{levels},
--   \mathsf{power}, s)$, the height as $\mathsf{levels}(\mathsf{levels}, s)$, the alphabet from the scale,
--   and the initial cell count from the controller — and it is parameterised by the parse schedule, so a
--   different schedule gives a different image. This file asserts neither existence nor stability of the
--   image; those are separate statements.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent image of the fixed-scale machine between operations.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers
import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery
import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
import Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport
/-!
Submission component: the split-ledger image definition only.
`A` reserves arena room and `E` bounds nonzero-cell growth; neither is computed here.
This file makes no initialization, stability, non-vacuity, or UniformSupport claim.
-/
namespace DynApproxIdx.Main.Wave6Cells
open DynBrooks RangeTree.RAM
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)

def frameRegion : Set ℕ := {a | 128 ≤ a ∧ a ≠ header + 2}

def FrameCellBound {w : ℕ} (B : ℕ) (m : ℕ → BitVec w) : Prop :=
  cellsIn m frameRegion ≤ (B : ℕ∞)

end DynApproxIdx.Main.Wave6Cells

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

def initAlphabet (sc U H : ℕ) : ℕ := sc + U + H + 68 * U + (71 + H) * U + 2

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.Wave12Counting
open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (header arenaSize levels directory firstSource PassRow)
open FixedScaleDispatch (overhead)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackImage (windows growth editCost queryCost)
open NativeFallbackLedger (counted)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (initAlphabet)

def GoodLedger {w : ℕ} (sc M X E A N n : ℕ) (T : List ℕ)
    (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
    NativeRejectedLive.Live (cap sc) U inv B top t L old T
      ⟨fun j => (m j).toNat, [], []⟩ ∧
    n ≤ N ∧ 0 < L.length ∧ L.length + (N - n) + 8 ≤ U ∧
    B ≤ sc + 1 ∧ M ≤ U ∧ top + (N - n) * A ≤ NativeEnterRejectedMode.width U ∧
    cellsIn m (counted U inv M) ≤ (X + n * E : ℕ) ∧ growth U M ≤ E

def fallbackImage {w : ℕ} (sc M X E A N : ℕ) : Image w := fun es ts _ m =>
  (m flagCell).toNat = 0 ∧ (es = [] → ts = []) ∧
  (es ≠ [] → GoodLedger sc M X E A N es.length ts (Function.update m flagCell 1))

def pairedImage (w sc M X E A N D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    fallbackImage sc M X E A N es ts coins m ∧
    ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state m) ∧
      ∀ mo, highReady (minSource D H) (dones mo)

def textImage (w sc M X E A N D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    pairedImage w sc M X E A N D H U ops arenas es ts coins m ∧
    ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state m) ∧
      (∀ mo, highReady (minSource D H) (dones mo)) ∧
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form (xs j)) =
          NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) j)

def goodImage (w sc M X E A N D H U dictScale B : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    textImage w sc M X E A N D H U ops arenas es ts coins m ∧
    ∃ top, NativeGoodGlobalDictionaryImage.Holds dictScale B top (state m)

def countingImage (w sc M X I E A N D H U dictScale B : ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    goodImage w sc M X E A N D H U dictScale B ops arenas es ts coins m ∧
    (es = [] → Wave6Cells.FrameCellBound I m)

abbrev initialCells (levels scale : ℕ) : ℕ := 13 + 5 * FixedScaleController.levels levels scale

def uniformImage (w sc M E A N nlevels power scale : ℕ)
    (ops : ℕ → FragmentPass) : (ℕ → BitVec w) → Image w :=
  let U := arenaSize nlevels power scale
  let H := levels nlevels scale
  let A0 := initAlphabet sc U H
  fun _η => countingImage w sc M 0 (initialCells nlevels scale) E A N directory H U A0 U
    ops (NativeParseLevelsInit.arenas (cap A0) U (67 * U) U H)


end DynApproxIdx.Main.Wave12Counting
#print axioms DynApproxIdx.Main.Wave12Counting.GoodLedger
#print sorries DynApproxIdx.Main.Wave12Counting.GoodLedger
#print axioms DynApproxIdx.Main.Wave12Counting.uniformImage
#print sorries DynApproxIdx.Main.Wave12Counting.uniformImage


