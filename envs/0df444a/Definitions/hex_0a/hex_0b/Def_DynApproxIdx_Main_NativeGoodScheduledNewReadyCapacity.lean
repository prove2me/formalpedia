-- Prove2me | Definitions.hex_0a.hex_0b.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity
-- name    : DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:10:18.713076+00:00
-- url     : https://prove2.me/theorems/0a0b50df-2851-5725-aa68-6c14eae05933
-- title:
--   Scheduled new-side loader capacity without circular readiness
-- statement:
--   Old-side readiness and publications, explicit new-row-size bounds, and the phase-adjusted fallback bank jointly prove that each new-side source span survives old publication. They also prove both numeric loader capacity inequalities without assuming new-side readiness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the non-circular hierarchy charge theorem and scheduled plan-level bank geometry.

import Definitions.hex_be.hex_1d.Def_DynApproxIdx_Main_NativeGoodScheduledPlanNewWindowGeometry
import Definitions.hex_db.hex_7a.Def_DynApproxIdx_Main_NativeScheduledNewCapacityFromSizes

namespace DynApproxIdx.Main.NativeGoodScheduledNewReadyCapacity
open NativeGoodScheduledPlanNewWindowGeometry NativeScheduledNewCapacityFromSizes
open NativeExecuteEditLayer NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open OrderedNameTable NumericParsePass

/-- Combine the non-circular hierarchy charge with concrete plan geometry to obtain the two
new-side loader capacities and preserve its source span, without presupposing new readiness. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew fallbackU : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits) (lower : ℕ → Edge),
    2 ≤ s → count (t 0) ≤ 8*s → 1 ≤ power → rawOld+rawNew ≤ 1 → H ≤ 6*(b+16)*s →
    10*b+100 ≤ power → arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → lower j = (e j).lower) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    (∀ j, j < H → 157 < top ∧ 157 < start j) →
    ∀ j, j < H → ∀ p : Plan, e j = p.edges → y j = p.right →
      p.current.U = arenaSize b power s → p.current.pass = j →
      p.bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j →
      p.newMiddle = middle fallbackU → p.after.length ≤ rawNew+2*j →
      WindowFrame .old top (words j) (start j) p.left.limit (c j) (d j) →
      DualPatchFringes.span (SignatureArena.observe (c j)).mem (NativePatchWindowLoad.startField .new)
        p.newMiddle (w j) (side j) p.edges.lower p.edges.upper p.after →
      DualPatchFringes.span (SignatureArena.observe (d j)).mem (NativePatchWindowLoad.startField .new)
        p.newMiddle (w j) (side j) p.edges.lower p.edges.upper p.after ∧
      top+words j+
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) < p.right.source ∧
      p.right.source+9*(p.right.size p.edges) ≤ p.right.limit

end DynApproxIdx.Main.NativeGoodScheduledNewReadyCapacity


