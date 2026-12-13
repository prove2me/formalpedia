-- Prove2me | Definitions.hex_75.hex_66.Def_DynApproxIdx_Main_NativeScheduledPairedArenaCharge
-- name    : DynApproxIdx_Main_NativeScheduledPairedArenaCharge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:09:56.38528+00:00
-- url     : https://prove2.me/theorems/75666f52-c68b-5538-afa5-87c88d7e13eb
-- title:
--   Paired scheduled charge fits the fixed-scale arena
-- statement:
--   Given valid ready windows over a hierarchy, sequential old-side table publication, linear bounds on patch text, one-symbol boundary contexts, an initial dictionary count of at most 8*s, and a hierarchy height at most 6(b+16)s, the sum of all old and new window charges is at most 68 times the fixed-scale arena size when its exponent is at least 10b+100.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the Prove2Me scheduled paired-window charge envelope and native_scheduled_charge_fits_arena.

import Definitions.hex_5b.hex_13.Def_DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope

namespace DynApproxIdx.Main.NativeScheduledPairedArenaCharge
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable

/-- Compose the paired-window schedule with a lifetime count and fixed-arena bound. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits),
    2 ≤ s → OrderedNameTable.count (t 0) ≤ 8*s →
    rawOld+rawNew ≤ 1 → H ≤ 6*(b+16)*s → 10*b+100 ≤ power →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Ready σ B top root .new (e j) (y j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).text.length ≤ rawNew+2*j) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    Finset.sum (Finset.range H) (fun j =>
      wordCharge (OrderedNameTable.count (t j)+(x j).size (e j))*(x j).size (e j) +
      wordCharge (OrderedNameTable.count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)) ≤
      68*FixedScaleController.arenaSize b power s

end DynApproxIdx.Main.NativeScheduledPairedArenaCharge


