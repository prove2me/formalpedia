-- Prove2me | Definitions.hex_c8.hex_2c.Def_DynApproxIdx_Main_NativeSignatureHeapFrame
-- name    : DynApproxIdx_Main_NativeSignatureHeapFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:48:08.887398+00:00
-- url     : https://prove2.me/theorems/c82cca44-b996-5dc4-b37f-5e8e37c242c8
-- title:
--   Transport physical signature trees across a preserved heap interval
-- statement:
--   A physical signature tree remains valid when its live node words are preserved and its allocation and key bounds grow. The reachable addresses are identical.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeSignatureHeapFrame
open RangeTree.RAM SignatureArena SignatureProvenance

def Spec : Prop :=
  ∀ (B R top lower bigger newTop root : ℕ) (u v : NatState) (x : Bin),
    placed B R top u.mem root x → B≤bigger → top≤newTop →
    (∀j∈roots u.mem root x,lower≤j) → (∀j,lower≤j → j<top → v.mem j=u.mem j) →
    placed bigger R newTop v.mem root x ∧ roots v.mem root x=roots u.mem root x
end DynApproxIdx.Main.NativeSignatureHeapFrame


