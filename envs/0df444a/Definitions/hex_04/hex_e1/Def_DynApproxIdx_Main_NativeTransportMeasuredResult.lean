-- Prove2me | Definitions.hex_04.hex_e1.Def_DynApproxIdx_Main_NativeTransportMeasuredResult
-- name    : DynApproxIdx_Main_NativeTransportMeasuredResult
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:14:06.09077+00:00
-- url     : https://prove2.me/theorems/04e17490-eba4-52b1-80c9-3e4351abd560
-- title:
--   Keep the full measured result across disjoint heap writes
-- statement:
--   The exact tree, companion state, and physical lookup survive any write outside their bounded source and companion bands.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d3.hex_cf.Def_DynApproxIdx_Main_NativeConstructQueryLayerFrame

namespace DynApproxIdx.Main.NativeTransportMeasuredResult
open RangeTree.RAM
open OrderedNameTable (Table)
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena Enough Result)

def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (top words : ℕ) (x : Table) (done : Finset ℕ) (s d : NatState),
    Enough a → top+words ≤ a.limit → Result mode a top words x done s →
    d.mem 6=s.mem 6 → d.mem 54=s.mem 54 →
    (∀i,128 ≤ i → i<a.jobs → d.mem i=s.mem i) →
    Result mode a top words x done d
end DynApproxIdx.Main.NativeTransportMeasuredResult


