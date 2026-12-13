-- Prove2me | Definitions.hex_ba.hex_11.Def_DynApproxIdx_Main_NativeScheduledNewSourceCapacity
-- name    : DynApproxIdx_Main_NativeScheduledNewSourceCapacity
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:19:56.061171+00:00
-- url     : https://prove2.me/theorems/ba114e57-dd6f-56ab-8779-ac419b3128f9
-- title:
--   Scheduled capacity transports to the prepared source address
-- statement:
--   If the fallback source lower bound lies at or below a prepared window's middle coordinate, and the prepared source is that middle coordinate minus its lower-boundary allowance, then every capacity value strictly below the fallback source allowance is also strictly below the prepared source address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Monotonicity of natural-number subtraction applied to the accepted new-window arena capacity bound.

import Definitions.hex_58.hex_2a.Def_DynApproxIdx_Main_NativeScheduledNewWindowArenaCapacity

namespace DynApproxIdx.Main.NativeScheduledNewSourceCapacity
open NativeExecutePatchPair NativeRunBoundaries NativeEnterRejectedMode

/-- Transport a scheduled fallback-source capacity bound to the concrete prepared source address. -/
def Spec : Prop :=
  ∀ (H fallbackU : ℕ) (lower : ℕ → Edge) (y : ℕ → WindowData)
    (capacity : ℕ → ℕ),
    (∀ j, j < H → capacity j < middle fallbackU-3*(lower j).toList.length) →
    (∀ j, j < H → middle fallbackU ≤ (y j).middle) →
    (∀ j, j < H → (y j).source=(y j).middle-3*(lower j).toList.length) →
    ∀ j, j < H → capacity j < (y j).source

end DynApproxIdx.Main.NativeScheduledNewSourceCapacity


