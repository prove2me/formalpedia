-- Prove2me | Definitions.hex_c0.hex_5c.Def_DynApproxIdx_Main_NativeGoodScheduledPublishedCapacity
-- name    : DynApproxIdx_Main_NativeGoodScheduledPublishedCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T10:26:44.869577+00:00
-- url     : https://prove2.me/theorems/c05c95ed-3e92-55b1-b2d1-450ec060df95
-- title:
--   Every operational old publication leaves room for both scheduled compiler charges
-- statement:
--   Fix a level in a phase-adjusted rebuilding schedule. Assume its old and new window sizes obey the schedule bounds, its dictionary grows by packing the preceding old rows, and its plan uses the scheduled fallback bank. Then every old publication of that window, with any operational word count allowed by the published contract, leaves enough room before the old segment start for the next new-side table and parse allocation. The conclusion is uniform over the chosen old publication witness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window capacity lemma for Theorem 1.1.

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
import Definitions.hex_44.hex_c3.Def_DynApproxIdx_Main_NativeScheduledSingleChargeBound
import Definitions.hex_1e.hex_4b.Def_DynApproxIdx_Main_NativePublishedOldCount
import Definitions.hex_3a.hex_d5.Def_DynApproxIdx_Main_NativeReadyWindowSize

namespace DynApproxIdx.Main.NativeGoodScheduledPublishedCapacity
open NativeGoodScheduledOldStartCapacity NativeScheduledSingleChargeBound
open NativeExecuteEditLayer NativeExecutePatchPair NativePublishedOldCount NativeReadyWindowSize
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeEnterRejectedMode NativeAdvanceEditPatchHeader NativeEmitParentPatch
open NativeNumericBatch OrderedNameTable NumericParsePass

/-- Every old publication of the scheduled window leaves room for both the old and new
compiler charges. The bound is uniform over the operational word count in `Published`. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew fallbackU : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits) (p : ℕ → Plan),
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
    (∀ j, j < H → e j = (p j).edges ∧ x j = (p j).left ∧ y j = (p j).right ∧
      (p j).current.U = arenaSize b power s ∧ (p j).current.pass = j ∧
      (p j).bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j) →
    ∀ j, j < H → ∀ words' start' root'' L'' g' (d' : DynBrooks.Config bits),
      Published σ B top words' start' root'' (e j) (x j) .old
        (w j) (side j) (t j) (L j) L'' g' d' →
      top+words'+wordCharge
        (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
        ≤ start'

end DynApproxIdx.Main.NativeGoodScheduledPublishedCapacity


