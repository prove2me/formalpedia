-- Prove2me | Definitions.hex_1b.hex_c1.Def_DynApproxIdx_Main_CountingLedger
-- name    : DynApproxIdx_Main_CountingLedger
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:27:04.687203+00:00
-- url     : https://prove2.me/theorems/1bc1a17b-29bd-54f8-8dfa-3a87c736e711
-- title:
--   Ledger invariant with separate arena-room and cell-growth parameters
-- statement:
--   For a fixed-scale dynamic approximate text index, the *ledger invariant* describes the
--   state of the machine between two operations. It records the raw live text of the fallback mode — the
--   sticky fallback flag raised, the eight-word fallback configuration, the arena cursor, the dictionary
--   root, the raw base tree that spells the current text over the shared vocabulary, and the inverse and
--   width planes — and it adds two **separate** resource parameters.
--
--   The parameter $A$ reserves arena room for each edit that is still to come: the machine carries
--   $\mathsf{top} + (N-n)\,A \le \mathsf{width}\,U$, where $n$ is the number of edits performed so far
--   and $N$ the length of the whole operation sequence. The parameter $E$ bounds the number of heap
--   cells a single edit may add, counting the repair of the parse hierarchy:
--   $\mathsf{cellsIn}\,(\mathsf{counted}\ U\ \mathsf{inv}\ M) \le X + n\,E$ together with
--   $\mathsf{growth}\,U\,M \le E$.
--
--   Keeping the two apart is what makes the invariant satisfiable. The room a future edit needs is
--   $\Theta(\log^2 s)$ per edit — $1120\log^2$ words of interning plus $1100\log^2$ words of word
--   splice — whereas the cells an edit adds are $\Theta(\log^4 s)$ because the parse hierarchy is
--   repaired level by level. A single parameter large enough for the second cannot fit an arena of
--   $\Theta(s)$ words, so the two roles must be played by different numbers. $M$ is the window bound,
--   chosen as $\mathsf{maxLen}\,k\,\sigma + k + 1$ because a residual query pattern of kind
--   $\mathsf{oneE}$ or $\mathsf{allE}$ can be as long as $|T| + k$; $\mathsf{sc}$ is the comparison
--   radix, $s$ plus the longest text and the largest delivered word.
--
--   On the empty history no ledger is required and the sticky flag is clear; on every nonempty history
--   the ledger holds of the flag-patched memory. The file also records the per-edit arena budget
--   $\mathsf{roomBudget}$ and the per-edit cell budget $\mathsf{cellBudget}$ used by the accompanying
--   statements.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; the ledger is the between-operation invariant of the fixed-scale machine.

/-
A cost-free ledger invariant for the fixed-scale dynamic approximating index.

`GoodLedger` is the raw-live text of the fallback mode together with two *separate*
resource parameters: `A`, which reserves arena room for the edits still to come, and
`E`, which bounds the heap cells one edit adds. Keeping them apart is what makes the
invariant satisfiable: a single parameter cannot both fit an arena of Θ(s) words and
dominate the Θ(log² s) interning and Θ(log² s) splice costs of one edit.
-/
import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery
import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Definitions.hex_9f.hex_2b.Def_DynApproxIdx_Main_NativeCellCountFrame
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant

namespace DynApproxIdx.Main.CountingLedger

open RangeTree.RAM
open OrderedNameTable
open NativeCellCountFrame (cellsIn)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth spliceBound)
open NativeFallbackLedger (counted)
open NativeDirectFixedScaleInvariant (Image)

/-- The raw live text of the fallback mode, with a separate arena-room parameter `A`
(for `N - n` further edits) and a separate per-edit cell-count parameter `E`. -/
def GoodLedger {w : ℕ} (sc M X E A N n : ℕ) (T : List ℕ) (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
    NativeRejectedLive.Live (cap sc) U inv B top t L old T ⟨fun j => (m j).toNat, [], []⟩ ∧
      n ≤ N ∧ 0 < L.length ∧ L.length + 8 ≤ U ∧ B ≤ sc + 1 ∧ M ≤ U ∧
      top + (N - n) * A ≤ width U ∧
      cellsIn m (counted U inv M) ≤ X + n * E ∧ growth U M ≤ E

/-- The good-mode ledger image: the sticky flag is clear, the empty history carries no
ledger, and every nonempty history satisfies `GoodLedger` on the flag-patched memory. -/
def ledgerImage {w : ℕ} (sc M X E A N : ℕ) : Image w :=
  fun es ts _ m =>
    (m NativeRejectedHardQuery.flagCell).toNat = 0 ∧ (es = [] → ts = []) ∧
      (es ≠ [] →
        GoodLedger sc M X E A N es.length ts
          (Function.update m NativeRejectedHardQuery.flagCell 1))

/-- The arena room one edit needs: its interning allocation, its word splice, and slack.
The interning term is `1120 * log²` and the splice term `1100 * log²`, so the coefficient
of `spliceBound M ^ 2` has to be at least their sum. -/
def roomBudget (M : ℕ) : ℕ :=
  1120 * (spliceBound M) ^ 2 + 1100 * (spliceBound M) ^ 2 + 8 * M + 64

/-- The cell count one edit may add: the platform's raw growth bound, or the parse-layer
repair charge, whichever is larger. -/
def cellBudget (U M H : ℕ) : ℕ := max (growth U M) (H * (2220 * (3 * H + 4) ^ 3))

/-- `M` must exceed every text and every residual pattern of the sequence, which is where
`k + 1` comes from: a residual `.oneE` or `.allE` pattern can be as long as `|T| + k`. -/
def windowBound (k : ℕ) (σ : List Op) : ℕ := maxLen k σ + k + 1

/-- The comparison radix: the scale plus the sequence's longest text and word. -/
def scaleBound (k s : ℕ) (σ : List Op) : ℕ := s + maxLen k σ + maxWord σ

end DynApproxIdx.Main.CountingLedger


