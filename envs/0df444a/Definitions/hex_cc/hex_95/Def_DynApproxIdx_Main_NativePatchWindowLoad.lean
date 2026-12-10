-- Prove2me | Definitions.hex_cc.hex_95.Def_DynApproxIdx_Main_NativePatchWindowLoad
-- name    : DynApproxIdx_Main_NativePatchWindowLoad
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:18:59.836369+00:00
-- url     : https://prove2.me/theorems/cc95261e-0aa8-5c8f-b661-0e0c8968baee
-- title:
--   Physical edit window loader
-- statement:
--   The control words identify the selected compact edit span, the persistent dictionary and the output reservation. The load reestablishes the patch-emission input, preserves both stored boundary multiplicities, and can save the parent rank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_b5.hex_23.Def_DynApproxIdx_Main_NativeMixedFringeWalk

namespace DynApproxIdx.Main.NativePatchWindowLoad
open DynBrooks RangeTree.RAM SignatureArena FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeRunBoundaries NativeInternedParsePass NativeNumericFormation NativeNumericBatch OrderedNameTable NativeFragmentSplit
open RangeTree.RAM.Expr (reg)

inductive Window | old | new

def startField : Window → ℕ | .old=>oldSpan | .new=>newSpan
def limitField : Window → ℕ | .old=>156 | .new=>157
def savedOrigin : ℕ := 155

def fields (which : Window) : List (ℕ×Expr) :=
  [(1,loadWord (header+10)),(6,loadWord (header+8)),(50,loadWord (header+9)),
   (58,loadWord (startField which)),(57,loadWord (startField which+1)),(59,loadWord (limitField which)),(60,loadWord (limitField which))]
def load (which : Window) := assigns (fields which)
def changed : Finset ℕ := {1,6,50,57,58,59,60}
def keepOrigin := Cmd.store (.lit savedOrigin) (reg 50)

structure Input (R B top last U src root : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ)
    (t : Table) (s : NatState) : Prop where
  headerFit : 157 < R
  control : s.mem (header+10)=B ∧ s.mem (header+8)=top ∧ s.mem (header+9)=root ∧ s.mem (limitField which)=last
  window : span s.mem (startField which) U w side a b xs
  source : src=U-3*a.toList.length
  middle : 131 ≤ U
  radix : B^3 < R ∧ B < R ∧ 2 < B
  topLo : 128 ≤ top
  capacity : top+wordCharge (count t+(narrow a b xs).length)*(narrow a b xs).length < src ∧
    src+9*(narrow a b xs).length ≤ last ∧ last < R
  symbols : (narrow a b xs).length < B ∧ (∀x∈(narrow a b xs),x < B) ∧ NativeNumericFormation.mass w (narrow a b xs) < R ∧
    count t+(narrow a b xs).length+1 < R
  tree : optionPlaced B R top (s.put 50 root) 50 t
  runBounds : mode=Pass.runs → (expanded a b xs).length < B ∧ NativeNumericFormation.mass w (expanded a b xs) < R ∧ s.mem 62=extra a ∧ s.mem 63=extra b

def Spec := (∀ (R B top last U src root : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge)
    (xs : List ℕ) (t : Table) (s : NatState),
  Input R B top last U src root which w side mode a b xs t s →
  ∃ d,BEval R (load which) s 7 d ∧ NativePatchEmission.Input R B top src last w side mode a b xs t d ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → d.mem i=s.mem i) ∧ (∀which,(load which).room) ∧
  (∀ (R : ℕ) (s : NatState),savedOrigin < R → s.mem 50 < R →
    BEval R keepOrigin s 1 (s.put savedOrigin (s.mem 50))) ∧ keepOrigin.room
end DynApproxIdx.Main.NativePatchWindowLoad


