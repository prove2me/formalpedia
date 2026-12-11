-- Prove2me | Definitions.hex_76.hex_31.Def_DynApproxIdx_Main_NativeInternWithProvenance
-- name    : DynApproxIdx_Main_NativeInternWithProvenance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:23:56.17797+00:00
-- url     : https://prove2.me/theorems/76315ddc-0bee-5f21-94d5-39a250ac328a
-- title:
--   Track the immutable source nodes reused by native signature interning
-- statement:
--   A reachable node of the post-interning dictionary below the original allocator belongs to the original dictionary. New nodes lie in the actual allocated suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport
import Definitions.hex_54.hex_cc.Def_DynApproxIdx_Main_NativePersistentIntern

namespace DynApproxIdx.Main.NativeInternWithProvenance
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup SignatureArena SignatureProvenance

def Spec : Prop :=
  (∀ (R B top : ℕ) (t : Table) (k : Key) (s : NatState), B^3<R → B<R → below B k → 128 ≤ top →
    top+1120*(nameLog t)^2<R → optCount t+1<R → Sound orderOps t → s.mem 6=top → s.mem 1=B →
    s.mem 7=(parts k).1 → s.mem 8=(parts k).2.1 → s.mem 9=(parts k).2.2 → optionPlaced B R top s 50 t →
    ∃ (cost words : ℕ) (d : NatState),cost≤1800*(nameLog t)^2 ∧ words≤1120*(nameLog t)^2 ∧ BEval R nativeIntern s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 56=(intern t k).1 ∧
      optionPlaced B R (top+words) d 54 (intern t k).2 ∧ Sound orderOps (intern t k).2 ∧
      ((lookup k t).found.isSome → words=0 ∧ d.mem 54=s.mem 50) ∧
      (∀j,j∈optional d 54 (intern t k).2 → j < top → j∈optional s 50 t) ∧
      ∀j,j∉internRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeIntern.room

end DynApproxIdx.Main.NativeInternWithProvenance


