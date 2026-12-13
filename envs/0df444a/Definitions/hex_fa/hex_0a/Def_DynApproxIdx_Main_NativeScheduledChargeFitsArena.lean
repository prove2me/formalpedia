-- Prove2me | Definitions.hex_fa.hex_0a.Def_DynApproxIdx_Main_NativeScheduledChargeFitsArena
-- name    : DynApproxIdx_Main_NativeScheduledChargeFitsArena
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:02:20.302471+00:00
-- url     : https://prove2.me/theorems/fa0a76f2-1cf6-54af-aa55-154bf145293b
-- title:
--   Scheduled parse charge fits the fixed-scale arena
-- statement:
--   Let s be a scale of at least two, let b be a nonnegative failure parameter, and let H be a hierarchy height no greater than 6(b+16)s. If the initial dictionary contains at most 8s entries and the paired old and new patch lengths sum to at most one, then the scheduled hierarchy charge fits within 68 times the arena size when the arena exponent is at least 10b+100.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Combines the Prove2Me scheduled paired-window charge envelope with the empty-initial-table lifetime count bound.

import Definitions.hex_5b.hex_13.Def_DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope

namespace DynApproxIdx.Main.NativeScheduledChargeFitsArena
open FixedScaleController NativeNumericBatch

/-- A polynomial schedule charge fits in the fixed-scale arena when the arena exponent is chosen
large enough in the failure parameter. -/
def Spec : Prop :=
  ∀ (b s power H baseCount rawOld rawNew : ℕ),
    2 ≤ s →
    baseCount ≤ 8*s →
    rawOld + rawNew ≤ 1 →
    H ≤ 6*(b+16)*s →
    10*b+100 ≤ power →
    let M := baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4
    wordCharge M * (H*(rawOld+rawNew+4*H+4)) ≤
      68*arenaSize b power s

end DynApproxIdx.Main.NativeScheduledChargeFitsArena


