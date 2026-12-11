-- Prove2me | Definitions.hex_09.hex_b2.Def_DynApproxIdx_Main_NativeTransportQueryMeasuredHealth
-- name    : DynApproxIdx_Main_NativeTransportQueryMeasuredHealth
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:32:21.05132+00:00
-- url     : https://prove2.me/theorems/09b28fd1-02d2-5e3d-972e-c056da057e7d
-- title:
--   Preserve transient measured rows through disjoint sampler writes
-- statement:
--   The registered transient rows and companion fields survive the sampler and fresh dictionary allocation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ca.hex_b6.Def_DynApproxIdx_Main_NativeTransportMeasuredHealth
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport

namespace DynApproxIdx.Main.NativeTransportQueryMeasuredHealth
open RangeTree.RAM
open NativeNumericFormation (Pass)
open NativeMeasuredSplice (Arena Healthy)
open MeasuredSpliceCompanion (base)

def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (start lo hi : ℕ) (done : Finset ℕ) (s d : NatState),
    Healthy mode a lo s.mem done → lo ≤ hi → lo ≤ a.limit →
    (∀p∈done,start ≤ p) →
    (∀j,start ≤ j → j < lo → d.mem j=s.mem j) →
    (∀p,p < a.limit → ∀j,j < 20 → d.mem (base a.C p+j)=s.mem (base a.C p+j)) →
    Healthy mode a hi d.mem done
end DynApproxIdx.Main.NativeTransportQueryMeasuredHealth


