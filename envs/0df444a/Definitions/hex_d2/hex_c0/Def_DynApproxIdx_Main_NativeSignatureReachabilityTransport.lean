-- Prove2me | Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport
-- name    : DynApproxIdx_Main_NativeSignatureReachabilityTransport
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:21:44.965099+00:00
-- url     : https://prove2.me/theorems/d2c023af-1863-5639-a46f-d034f4a86e4c
-- title:
--   Transport a signature tree through sparse disjoint writes
-- statement:
--   A resident signature tree and all of its reachable node addresses are determined by the thirteen words of each allocated node. Unrelated gaps in the arena may change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeSignatureReachabilityTransport
open RangeTree.RAM SignatureArena SignatureProvenance
open OrderedNameTable (Table)

def Frames (m n : ℕ→ℕ) (ps : Finset ℕ) :=
  ∀p∈ps,∀j,j < 13 → n (p+j)=m (p+j)

def Spec : Prop :=
  (∀ (B R top lower bigger newTop root : ℕ) (m n : ℕ→ℕ) (x : Bin),
    placed B R top m root x → B ≤ bigger → top ≤ newTop →
    (∀j∈roots m root x,lower ≤ j) → Frames m n (roots m root x) →
    placed bigger R newTop n root x ∧ roots n root x=roots m root x) ∧
  (∀(B R top root : ℕ) (m : ℕ→ℕ) (x : Bin),
    placed B R top m root x → ∀p∈roots m root x,128 ≤ p ∧ p+13 ≤ top) ∧
  (∀ (B R top bigger newTop r q : ℕ) (s d : NatState) (t : Table),
    optionPlaced B R top s r t → B ≤ bigger → top ≤ newTop → d.mem q=s.mem r →
    Frames s.mem d.mem (optional s r t) →
    optionPlaced bigger R newTop d q t ∧ optional d q t=optional s r t)
end DynApproxIdx.Main.NativeSignatureReachabilityTransport


