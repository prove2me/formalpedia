-- Prove2me | Definitions.hex_72.hex_0a.Def_AdaptiveRefresh_Main_RAMExactState
-- name    : AdaptiveRefresh_Main_RAMExactState
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:10:03.0017+00:00
-- url     : https://prove2.me/theorems/720a4713-031c-5fd1-8686-17c6c6a57264
-- title:
--   Ready state of the exact-storage RAM
-- statement:
--   The ready-state predicate describes the packed live edges, the edge-ID index, and the instruction and register state at a yield. The output predicate records the cost at each completed deletion.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation

structure ExactStorageReady (base : ℕ) (s : InteractionState) : Prop where
  pc : s.machine.pc = exactStorageYieldAddress
  rzero : s.machine.nr 0 = 0
  rone : s.machine.nr 1 = 1
  rbase : s.machine.nr 2 = base
  notDone : s.done = false
  notHalted : s.machine.halted = false
  separate : 3 * s.machine.nm 0 < base
  packed : (readOutput s.machine).Perm s.G
  weights : ∀ i < s.machine.nm 0, s.machine.rm i = 1
  indices : ∀ i < s.machine.nm 0,
    s.machine.nm (base + s.machine.nm (3 * i + 1)) = i + 1

def ExactTimedOutputs (G : Graph) (first : ℕ) (outs : List Snapshot) : Prop :=
  ∀ j o, outs[j]? = some o →
    o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27*j

end AdaptiveRefresh.Main.RAMImplementation


