-- Prove2me | Definitions.hex_44.hex_c3.Def_DynApproxIdx_Main_NativeScheduledSingleChargeBound
-- name    : DynApproxIdx_Main_NativeScheduledSingleChargeBound
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T09:26:54.315231+00:00
-- url     : https://prove2.me/theorems/44c3785a-a345-5747-85f2-3930ee7d0808
-- title:
--   A single scheduled parse allocation fits within one arena
-- statement:
--   For the fixed-scale schedule and its row-growth bounds, each level’s dictionary and parse allocation is at most one parse arena. The large-schedule case follows from the aggregate charge envelope; the short-schedule case follows directly from the exponent margin.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale per-level capacity lemma for Theorem 1.1.

import Definitions.hex_fa.hex_0a.Def_DynApproxIdx_Main_NativeScheduledChargeFitsArena

namespace DynApproxIdx.Main.NativeScheduledSingleChargeBound
open FixedScaleController NativeNumericBatch

/-- A single scheduled level's parse allocation is much smaller than the full parse arena.
The exponent chosen for the fixed scale absorbs the largest possible level size and dictionary
charge, not just the sum-of-levels envelope. -/
def Spec : Prop :=
  ∀ (b s power H baseCount rawOld rawNew j N n : ℕ),
    2 ≤ s → baseCount ≤ 8*s → rawOld+rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → 10*b+100 ≤ power → j < H →
    N ≤ baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4 →
    n ≤ rawNew+2*j+2 →
    wordCharge N*n ≤ arenaSize b power s

end DynApproxIdx.Main.NativeScheduledSingleChargeBound


