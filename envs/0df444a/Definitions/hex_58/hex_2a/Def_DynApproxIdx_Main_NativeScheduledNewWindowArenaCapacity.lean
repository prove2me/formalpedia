-- Prove2me | Definitions.hex_58.hex_2a.Def_DynApproxIdx_Main_NativeScheduledNewWindowArenaCapacity
-- name    : DynApproxIdx_Main_NativeScheduledNewWindowArenaCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:15:31.572895+00:00
-- url     : https://prove2.me/theorems/582ab3a9-0298-570c-8910-815a5139036f
-- title:
--   Scheduled new-side window capacity inside fallback arena
-- statement:
--   For a paired parse hierarchy whose complete old and new window charge is bounded by 68 times the parse arena, every individual new-side publication charge fits below the corresponding source in the one-scale larger fallback arena, assuming the updated top lies within the parse arena and each lower boundary has at most one token.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of native_scheduled_paired_arena_charge, the single-window capacity bound, and the fact that a summand is bounded by the sum.

import Definitions.hex_75.hex_66.Def_DynApproxIdx_Main_NativeScheduledPairedArenaCharge
import Definitions.hex_bb.hex_e9.Def_DynApproxIdx_Main_NativeNewWindowCapacityFromChargeEnvelope

namespace DynApproxIdx.Main.NativeScheduledNewWindowArenaCapacity
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable
open FixedScaleController NativeEnterRejectedMode

/-- Each scheduled new-side table charge fits below its fallback source once the complete
old/new schedule fits within the parse arena. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits) (fallbackU : ℕ)
    (lower : ℕ → Edge),
    2 ≤ s → count (t 0) ≤ 8*s → rawOld+rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → 10*b+100 ≤ power → arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → lower j = (e j).lower) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Ready σ B top root .new (e j) (y j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).text.length ≤ rawNew+2*j) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    ∀ j, j < H →
      top+words j+
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) <
          middle fallbackU-3*(lower j).toList.length

end DynApproxIdx.Main.NativeScheduledNewWindowArenaCapacity


