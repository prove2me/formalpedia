-- Prove2me | Definitions.hex_8a.hex_34.Def_DynApproxIdx_Main_PhaseSlicing
-- name    : DynApproxIdx_Main_PhaseSlicing
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:36:47.893534+00:00
-- url     : https://prove2.me/theorems/8a3409c2-31fe-51dd-bc6e-41fc0133f9ec
-- title:
--   Remaining source steps and completed-read flag of a replay phase
-- statement:
--   In each replay round, both the frozen worker and the background source spend the lesser of their remaining instructions and the round budget until the first positive service credit. At that credit they finish all remaining work. The exact completed flag includes the case in which a zero-credit round stops on the last instruction before detecting the blocked read. Any task within the half-phase deadline spends at most one round budget even at the first positive credit. The source startup bound K times the scale implies this deadline for the actual initial source configuration, with every earlier instruction still running.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Incremental initialization during the first half of a replay phase.

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds
namespace DynApproxIdx.Main.NativeFIFO.PhaseSlicing
/-- Remaining instructions of an initializer with total time N after r rounds. At the first
positive replay credit, the controller finishes every remaining initialization instruction. -/
def remaining (first q N r : ℕ) := if first≤r then 0 else N-r*q
/-- At a zero-credit boundary, an exact quota preempts the test for the last blocked read.
Positive credit forces that test, including when the preceding quota ended exactly there. -/
def ready (first q N r : ℕ) := decide (first≤r ∨ N<r*q)
end DynApproxIdx.Main.NativeFIFO.PhaseSlicing


