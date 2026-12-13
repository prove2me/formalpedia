-- Prove2me | Definitions.hex_75.hex_72.Def_DynApproxIdx_Main_NativeScheduledNarrowFitsParseScale
-- name    : DynApproxIdx_Main_NativeScheduledNarrowFitsParseScale
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:53:47.538176+00:00
-- url     : https://prove2.me/theorems/7572b8bc-992e-5dad-961f-ccf4dad01fc7
-- title:
--   Scheduled narrow windows fit the parse-scale capacity
-- statement:
--   If levelwise new-row growth is bounded by the raw edit size plus twice the level, and the two boundary fragments contribute at most two rows, then the native loader's 9-words-per-row capacity fits within the parse-scale arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the schedule height bound and FixedScaleController.arenaSize formula.

import Definitions.hex_fa.hex_0a.Def_DynApproxIdx_Main_NativeScheduledChargeFitsArena

namespace DynApproxIdx.Main.NativeScheduledNarrowFitsParseScale
open FixedScaleController

/-- A level's narrow patch window, including two one-fragment boundaries, fits in the
parse-scale bank whenever the scheduled row-growth bound holds. -/
def Spec : Prop :=
  ∀ (b s power H rawNew j n : ℕ),
    2 ≤ s → 1 ≤ power → rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → j < H → n ≤ rawNew+2*j+2 →
    9*n+4 ≤ arenaSize b power s

end DynApproxIdx.Main.NativeScheduledNarrowFitsParseScale


