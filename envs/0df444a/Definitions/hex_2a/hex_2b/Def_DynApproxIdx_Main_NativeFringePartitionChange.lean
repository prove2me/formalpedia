-- Prove2me | Definitions.hex_2a.hex_2b.Def_DynApproxIdx_Main_NativeFringePartitionChange
-- name    : DynApproxIdx_Main_NativeFringePartitionChange
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:50:19.575476+00:00
-- url     : https://prove2.me/theorems/2a2bd7fb-0571-5cb3-924a-ff24574989ac
-- title:
--   Transfer a serialized fringe plan to another hypothetical side assignment
-- statement:
--   Replacing a finite vocabulary partition preserves the non-side read invariants of the compact compression arm, when the untouched memory spans lie outside the side plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Journaled random partition preparation for two-fringe substring recompression.

import Definitions.hex_50.hex_0d.Def_DynApproxIdx_Main_NativeRealizeArmPartition

namespace DynApproxIdx.Main.NativeFringePartitionChange
open DynBrooks RangeTree.RAM TemporarySideJournal NativeSubstringArmExecution
open NativeRealizeArmPartition NativeReadyPartitionInvocation

def Spec := ∀ (R N top : ℕ) (a : Invocation) (p : Planes) (s : NatState) (side : ℕ→Bool),
  Disjoint a p N top → a.ready R (hypothetical a s) → (replace a side).ready R (hypothetical (replace a side) s)
end DynApproxIdx.Main.NativeFringePartitionChange


