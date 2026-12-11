-- Prove2me | Definitions.hex_ca.hex_b6.Def_DynApproxIdx_Main_NativeTransportMeasuredHealth
-- name    : DynApproxIdx_Main_NativeTransportMeasuredHealth
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:18:42.898223+00:00
-- url     : https://prove2.me/theorems/cab63600-e7b7-5128-b50d-ffa8c4b7edb0
-- title:
--   Carry measured heap health through allocation of fresh name records
-- statement:
--   Advancing the allocation frontier preserves each previously measured row when its source and companion addresses are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_04.hex_e1.Def_DynApproxIdx_Main_NativeTransportMeasuredResult

namespace DynApproxIdx.Main.NativeTransportMeasuredHealth
open RangeTree.RAM
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena Healthy)
open MeasuredSpliceCompanion (base)

/-- Fresh name allocations may advance the source cursor without changing any
measured rows or marking any new companion records. -/
def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (lo hi : ℕ) (done : Finset ℕ) (s d : NatState),
    Healthy mode a lo s.mem done → lo ≤ hi → lo ≤ a.limit →
    (∀j,128 ≤ j → j < lo → d.mem j=s.mem j) →
    (∀p,p < a.limit → ∀j,j < 20 → d.mem (base a.C p+j)=s.mem (base a.C p+j)) →
    Healthy mode a hi d.mem done
end DynApproxIdx.Main.NativeTransportMeasuredHealth


