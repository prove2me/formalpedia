-- Prove2me | Definitions.hex_46.hex_cc.Def_DynApproxIdx_Main_NativeStaticBuildDispatch
-- name    : DynApproxIdx_Main_NativeStaticBuildDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:49:46.53727+00:00
-- url     : https://prove2.me/theorems/46cc725c-4fe4-5f10-816f-bb1474bf5c27
-- title:
--   Dispatch the next instruction of a paused static build
-- statement:
--   The native program reads the saved virtual program counter and executes precisely the selected source step on the shared heap.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6d.hex_52.Def_DynApproxIdx_Main_NativeSharedBuildStep

namespace DynApproxIdx.Main.NativeStaticBuildDispatch
open DynBrooks RangeTree.RAM
open NativeSharedBuildStep (Ready image mapped visible update written)
open NativeSavedWordFrame (setPC)

def testPC (boundary : ℕ) := Block.seq (constCode 9 boundary) (.prim (.sub 10 8 9))
def select (base : ℕ) : List NativeSharedBuildStep.Op → Block
  | [] => .skip
  | o::more => .seq (testPC (base+1)) (.branch 10 (o.block base) (select (base+1) more))
def stepCode (ops : List NativeSharedBuildStep.Op) := Block.seq (.prim (.load 8 63)) (select 0 ops)

def Summary {w : ℕ} (f pc : ℕ) (o : NativeSharedBuildStep.Op) (s d : State w) :=
  (d.mem f).toNat=o.destination f s pc ∧ (d.mem 63).toNat=f ∧
  (∀i,visible f i → image f d i=update (image f s) (o.writes f s) i) ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,11 ≤ i → i≠f → i∉written f (o.writes f s) → d.mem i=s.mem i

def Compare : Prop :=
  ∀ (w p j : ℕ) (s : State w),2*p < 2^w → 2*j < 2^w → (s.mem 8).toNat=j →
    ∃ n u,n≤(testPC p).size ∧ Exec (testPC p) s n u ∧
      (u.mem 10).msb=decide (j < p) ∧ (u.mem 8).toNat=j ∧
      u.input=s.input ∧ u.output=s.output ∧ ∀i,11 ≤ i → u.mem i=s.mem i

def Dispatch : Prop :=
  ∀ (w f pc : ℕ) (ops : List NativeSharedBuildStep.Op) (o : NativeSharedBuildStep.Op) (s : State w),
    ops[pc]?=some o → 2*(ops.length+1) < 2^w → (s.mem f).toNat=pc → Ready f pc o s →
    ∃ (cost : ℕ) (d : State w),cost ≤ (stepCode ops).size ∧ Exec (stepCode ops) s cost d ∧ Summary f pc o s d
def Spec : Prop := Compare ∧ Dispatch
end DynApproxIdx.Main.NativeStaticBuildDispatch


