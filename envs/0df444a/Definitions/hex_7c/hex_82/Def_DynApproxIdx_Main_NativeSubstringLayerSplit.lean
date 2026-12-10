-- Prove2me | Definitions.hex_7c.hex_82.Def_DynApproxIdx_Main_NativeSubstringLayerSplit
-- name    : DynApproxIdx_Main_NativeSubstringLayerSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:36:12.163121+00:00
-- url     : https://prove2.me/theorems/7c82e83d-0e39-590b-8ad9-c495188714be
-- title:
--   Physical plans for advancing a two-fringe substring view
-- statement:
--   The native program descends the persistent row tree at the current substring endpoints. It writes one eight-word compression job if the shared interior is spent and two jobs if an interior survives, together with the next interval. Applying the jobs gives exactly the indexed substring view after one pass. The persistent split and planning cost at most 192(h+1)+71 steps, where h is the global row-tree height, and the next fringe has at most two more symbols than the current one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring parsing on persistent run and half levels.

import Definitions.hex_2e.hex_5a.Def_DynApproxIdx_Main_NativeSubstringCompression
import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit

namespace DynApproxIdx.Main.NativeSubstringLayerSplit
open NativeNumericFormation NativeFragmentEndpoint NativeParseInfo NativeContextRead NativeSubstringPassInput IndexedFragmentKeys
open SubstringFringeView SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

structure Arm where
  leftBase : ℕ
  left : List ParseSymbol
  rightBase : ℕ
  right : List ParseSymbol
  l : Option FragmentRow
  r : Option FragmentRow
def Arm.words (name : ParseSymbol→ℕ) (u : Arm) : List ℕ :=
  [u.leftBase,u.left.length,u.rightBase,u.right.length,(nameWord name u.l).1,(nameWord name u.l).2,(nameWord name u.r).1,(nameWord name u.r).2]
def Arm.value (op : FragmentPass) (u : Arm) := compress op u.left u.l u.r u.right

inductive Tasks
 | one (both : Arm)
 | two (x y : ℕ) (left right : Arm)
def Tasks.words (name : ParseSymbol→ℕ) : Tasks→List ℕ
 | .one u=>[1,0,0]++u.words name
 | .two x y u v=>[2,x,y]++u.words name++v.words name
def Tasks.view (op : FragmentPass) : Tasks→View
 | .one u=>⟨u.value op,0,0,[]⟩
 | .two x y u v=>⟨u.value op,x,y,v.value op⟩

def tasks (op : FragmentPass) (w : List ParseSymbol) (v : View) (lp rp : ℕ) :=
  let f:=fragmentCut op (layerSlice w v.first v.stop)
  let x:=lookupLeftCut op w v.first
  let y:=lookupRightCut op w v.stop
  if x<y then Tasks.two x y ⟨lp,v.left,rp,[],f.left,none⟩ ⟨lp,[],rp,v.right,none,f.right⟩
  else Tasks.one ⟨lp,v.left,rp,v.right,f.left,f.right⟩

def fullFields : List Expr := [1,0,0,reg 16,reg 17,reg 18,reg 19,reg 52,reg 51,reg 56,reg 55]
def splitFields : List Expr := [2,reg 57,reg 58,reg 16,reg 17,reg 18,0,reg 52,reg 51,0,0,reg 16,0,reg 18,reg 19,0,0,reg 56,reg 55]
def writeTasks := Cmd.ifLt (reg 57) (reg 58) (emitFields 20 0 splitFields) (emitFields 20 0 fullFields)
def program (mode : Pass) := Cmd.seq (NativeFragmentSplit.program mode) writeTasks

def Spec : Prop :=
  (∀ (op : FragmentPass) (R C q root out lp rp : ℕ) (decode : ℕ→ParseSymbol) (name : ParseSymbol→ℕ)
      (t : Option Bin) (s : NatState) (v : View),
    let w:=NativeFragmentEndpoint.words decode t
    let jobs:=tasks op w v lp rp
    128 ≤ q → q+19 ≤ out → out+19<R → lp<R → rp<R → v.left.length<R → v.right.length<R →
    v.first≤v.stop → v.stop≤w.length → s.mem 16=lp → s.mem 17=v.left.length → s.mem 18=rp → s.mem 19=v.right.length → s.mem 20=out →
    s.mem 36=C → s.mem 37=q → s.mem 44=root → s.mem 45=v.first → s.mem 50=v.stop → s.mem 46=w.length →
    Frontier R C q op decode name s.mem root t →
    ∃ (cost : ℕ) (d : NatState),cost≤192*(NativeFragmentEndpoint.depth t+1)+71 ∧ BEval R (program (kind op)) s cost d ∧
      wordsAt d.mem out (jobs.words name) ∧ jobs.view op=advance op (arrayLeft (makeRow op w)) (arrayRight (makeRow op w)) v ∧
      (jobs.view op).fringe≤v.fringe+2 ∧ (jobs.view op).tokens (op.apply w)=op.apply (v.tokens w) ∧
      (jobs.view op).first≤(jobs.view op).stop ∧ (jobs.view op).stop≤(op.apply w).length ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉NativeFragmentSplit.scratch → (i<q+10 ∨ q+19 ≤ i) → (i<out ∨ out+(jobs.words name).length ≤ i) → d.mem i=s.mem i) ∧
    ∀mode,(program mode).room
end DynApproxIdx.Main.NativeSubstringLayerSplit


