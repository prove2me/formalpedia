-- Prove2me | Definitions.hex_db.hex_7a.Def_DynApproxIdx_Main_NativeScheduledNewCapacityFromSizes
-- name    : DynApproxIdx_Main_NativeScheduledNewCapacityFromSizes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:04:22.643592+00:00
-- url     : https://prove2.me/theorems/db7a6753-0529-5e38-8593-d3a271232a02
-- title:
--   Non-circular scheduled new-window charge capacity
-- statement:
--   The hierarchy's fixed-arena charge bound yields a per-level new-window source-capacity inequality using old-side readiness and publication plus explicit scheduled row sizes. It does not assume new-side readiness or the capacity condition it derives.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the non-circular paired charge envelope, fixed-arena charge arithmetic, and one-scale fallback source capacity.

import Definitions.hex_ef.hex_64.Def_DynApproxIdx_Main_NativeScheduledPairedChargeEnvelopeFromSizes
import Definitions.hex_bb.hex_e9.Def_DynApproxIdx_Main_NativeNewWindowCapacityFromChargeEnvelope
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeScheduledNewCapacityFromSizes
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable
open FixedScaleController NativeEnterRejectedMode

/-- Derive each new-side source-capacity bound from old-side publications and explicit row
sizes, without assuming the new-side Ready premise. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits) (fallbackU : ℕ)
    (lower : ℕ → Edge),
    2 ≤ s → count (t 0) ≤ 8*s → rawOld+rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → 10*b+100 ≤ power → arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → lower j = (e j).lower) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    ∀ j, j < H →
      top+words j+
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) <
          middle fallbackU-3*(lower j).toList.length

end DynApproxIdx.Main.NativeScheduledNewCapacityFromSizes


