-- Prove2me | Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
-- name    : DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T09:44:56.32278+00:00
-- url     : https://prove2.me/theorems/4bd43289-caa6-55bd-86b0-7ce226cc6b30
-- title:
--   The old published row array leaves room for the next scheduled table build
-- statement:
--   For each level in the phase adjusted schedule, the new dictionary and parse allocation fits before the old published row array. A per level charge uses at most one parse arena; the prior array begins after the fixed scale’s large fallback bank offset, and the published row count consumes at most six cells per concrete row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window capacity lemma for Theorem 1.1.

import Definitions.hex_0a.hex_0b.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity
import Definitions.hex_44.hex_c3.Def_DynApproxIdx_Main_NativeScheduledSingleChargeBound

namespace DynApproxIdx.Main.NativeGoodScheduledOldStartCapacity
open NativeGoodScheduledNewReadyCapacity NativeScheduledSingleChargeBound
open NativeExecuteEditLayer NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open OrderedNameTable NumericParsePass

/-- The phase-adjusted old bank has enough margin for one level's new-side compiler allocation,
including the cells reserved for the previously published old rows. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew fallbackU : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits),
    2 ≤ s → count (t 0) ≤ 8*s → 1 ≤ power → rawOld+rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → 10*b+100 ≤ power →
    arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    ∀ j, j < H → ∀ p : Plan, e j = p.edges → x j = p.left → y j = p.right →
      p.current.U = arenaSize b power s → p.current.pass = j →
      p.bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j →
      top+words j+
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) ≤ start j

end DynApproxIdx.Main.NativeGoodScheduledOldStartCapacity


