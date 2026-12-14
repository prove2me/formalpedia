-- Prove2me | Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage
-- name    : DynApproxIdx_Main_ReachableSplitLedgerImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:36:57.395617+00:00
-- url     : https://prove2.me/theorems/d4d34fa8-d91b-5e36-9482-fc25228a8e75
-- title:
--   The reachable split-ledger image and its room and growth budgets
-- statement:
--   **Definition.** The *reachable* split-ledger image of the dynamic index, and the two budget parameters it is stated at.
--
--   The per-state assertion is the published `SplitLedgerImage` chain with one conjunct strengthened: the raw ledger bounds the interned vocabulary by the *edit history*, $|L| \le n$, instead of only by the sequence length. This matters because deleted letters stay interned, so the number of names is governed by how many edits have happened, not by the current text. The ledger carries the arena cursor $top$ with the reservation
--   $$top + (N-n)\cdot A \le \mathrm{width}(U),$$
--   one per remaining edit, and the cell bound
--   $$\mathrm{cellsIn}\,m\,(\mathrm{counted}\,U\,inv\,M) \;\le\; X + n\cdot E .$$
--   The room parameter and the growth parameter are deliberately separate: $A$ is the history room budget (a splice term plus an interning term growing like $\log^2$ of the history length) and $E$ is the growth budget of one edit.
--
--   Around the ledger sit the parts of the persistent image a residual query needs: the no-letter parse hierarchy with its completion sets, the per-level text semantics, the global dictionary at its own scale, the empty-history occupancy bound and the empty-history seed layout (`HistoryStartLayout`, which drops the old `HistoryStart`'s unconditionally false conjunct $0 < N$ so that the empty operation sequence can initialize). `reachableUniformImage` specialises all of it to a controller layout at `(levels, power)` with a free per-workload parse schedule, and `finalUniformImage` is the assembly image at power one with $A$ and $E$ as above.
--
--   **Role.** This is the image the final assembly quantifies over. The published `SplitLedgerImage` is the weaker chain that the earlier waves proved against; it is kept as published, and `HistoryGoodLedger` projects onto its `GoodLedger`, but the converse does not hold, so assembly statements must be made against this chain.
--
--   Definitions only — no stability, initialization, non-vacuity or handler claim is made here.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the persistent between-operations image with a history-indexed dictionary allowance. Extends DynApproxIdx_Main_SplitLedgerImage (8440edb0-a356-5e86-be65-3fbf1495674e) and DynApproxIdx_Main_HistoryRoomBudget (41e15115-b212-50d5-805a-06f65d281859).

import Definitions.hex_84.hex_40.Def_DynApproxIdx_Main_SplitLedgerImage
import Definitions.hex_41.hex_e1.Def_DynApproxIdx_Main_HistoryRoomBudget
import Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice

/-!
The reachable (history-aware) split-ledger image and its two budget parameters.

This is the image the final assembly uses.  It differs from the published
`SplitLedgerImage` chain in exactly one conjunct of the raw ledger — the
vocabulary is bounded by the edit history, `L.length ≤ n`, not merely by the
sequence length — and it carries the empty-history seed layout as part of the
per-state assertion.  Definitions only: no stability, initialization,
non-vacuity or handler claim is made here.
-/

namespace DynApproxIdx.Main

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory levels arenaSize PassRow)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (initAlphabet)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth)
open NativeCellCountFrame (cellsIn)
open NativeFallbackLedger (counted)
open NativeDirectFixedScaleInvariant (Image)
open Wave12Counting

namespace CountingAudit

/-- The commitment cost of relaying the whole parse hierarchy once. -/
def hierarchyRelayAllowance (H : ℕ) : ℕ := H * NativeRelayCommitPatch.charge H

end CountingAudit

namespace Wave12Counting

/-- The interned-scale bound of a workload: the scale plus the widest text and
the alphabet. -/
def scaleBound (k s : ℕ) (σ : List Op) : ℕ := s + maxLen k σ + maxWord σ

/-- The nonzero-cell growth allowed to one edit: the raw growth at the window
bound, or the hierarchy relay, whichever is larger. -/
def growthBudget (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  max (growth (arenaSize nlevels power s) (windowBound k σ))
    (CountingAudit.hierarchyRelayAllowance (levels nlevels s))

/-- The static cell allowance of a workload at its history length. -/
def allocation (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  initialCells nlevels s + σ.length * growthBudget nlevels power k s σ +
    2 * windowBound k σ + 777

end Wave12Counting

namespace Wave12Edit

/-- The split ledger with the reachable-dictionary estimate: every published
conjunct of `GoodLedger`, plus that the vocabulary is no longer than the edit
history. -/
def HistoryGoodLedger {w : ℕ} (sc M X E A N n : ℕ) (T : List ℕ)
    (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
    NativeRejectedLive.Live (cap sc) U inv B top t L old T
      (NativeGoodPairedImage.state m) ∧
    n ≤ N ∧ 0 < L.length ∧ L.length + (N - n) + 8 ≤ U ∧
    B ≤ sc + 1 ∧ M ≤ U ∧ top + (N - n) * A ≤ width U ∧
    cellsIn m (counted U inv M) ≤ (X + n * E : ℕ) ∧ growth U M ≤ E ∧
    L.length ≤ n

/-- The reachable raw ledger, still separate from the parse and dictionary
parts of the image. -/
def historyFallbackImage {w : ℕ} (sc M X E A N : ℕ) : Image w :=
  fun es ts _ m =>
    (m flagCell).toNat = 0 ∧ (es = [] → ts = []) ∧
    (es ≠ [] → HistoryGoodLedger sc M X E A N es.length ts
      (Function.update m flagCell 1))

end Wave12Edit

namespace Wave14Counting

/-- Empty-history seed layout, without the unconditionally false conjunct the
old `HistoryStart` carried for the empty operation sequence. -/
def HistoryStartLayout {w : ℕ} (sc M A N : ℕ) (m : ℕ → BitVec w) : Prop :=
  ∃ (U top B : ℕ),
    (m (header + 7)).toNat = U ∧ (m (header + 8)).toNat = top ∧
    (m (header + 10)).toNat = B ∧ (m directory).toNat = 0 ∧
    (m (header + 3)).toNat = 0 ∧
    256 ≤ U ∧ NativeEnterRejectedMode.scratch U (69 * U + 22) + 28 < cap sc ∧
    160 < top ∧ 3 ≤ B ∧ N + 8 ≤ U ∧ M ≤ U ∧ top + N * A ≤ width U

/-- The reachable ledger plus the no-letter parse hierarchy. -/
def reachablePairedImage (w sc M X E A N D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    Wave12Edit.historyFallbackImage sc M X E A N es ts coins m ∧
    ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state m) ∧
      ∀ mo, highReady (minSource D H) (dones mo)

/-- The same with the per-level text semantics. -/
def reachableTextImage (w sc M X E A N D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    reachablePairedImage w sc M X E A N D H U ops arenas es ts coins m ∧
    ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state m) ∧
      (∀ mo, highReady (minSource D H) (dones mo)) ∧
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form (xs j)) =
          NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) j)

/-- The same with the global dictionary at its own scale. -/
def reachableGoodImage (w sc M X E A N D H U dictScale B : ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    reachableTextImage w sc M X E A N D H U ops arenas es ts coins m ∧
    ∃ top, NativeGoodGlobalDictionaryImage.Holds dictScale B top (state m)

/-- The same with the empty-history occupancy and seed layout. -/
def reachableCountingImage (w sc M X I E A N D H U dictScale B : ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena) : Image w :=
  fun es ts coins m =>
    reachableGoodImage w sc M X E A N D H U dictScale B ops arenas es ts coins m ∧
    (es = [] → Wave6Cells.FrameCellBound I m) ∧
    (es = [] → HistoryStartLayout sc M A N m)

/-- Standard layout with a free per-workload parse schedule. -/
def reachableUniformImage (w sc M E A N nlevels power scale : ℕ)
    (ops : ℕ → FragmentPass) : (ℕ → BitVec w) → Image w :=
  let U := arenaSize nlevels power scale
  let H := levels nlevels scale
  let A0 := initAlphabet sc U H
  fun _η => reachableCountingImage w sc M 0 (initialCells nlevels scale) E A N
    directory H U A0 U ops (NativeParseLevelsInit.arenas (cap A0) U (67 * U) U H)

/-- The assembly image: the reachable ledger at power one, with the history room
budget as its room parameter and the growth budget as its cell parameter. -/
def finalUniformImage (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    (ℕ → BitVec w) → Image w :=
  reachableUniformImage w (Wave12Counting.scaleBound k s σ) (Wave12Counting.windowBound k σ)
    (Wave12Counting.growthBudget 0 1 k s σ)
    (Wave12Edit.historyRoomBudget (Wave12Counting.windowBound k σ) σ.length)
    σ.length 0 1 s ops

end Wave14Counting

end DynApproxIdx.Main


