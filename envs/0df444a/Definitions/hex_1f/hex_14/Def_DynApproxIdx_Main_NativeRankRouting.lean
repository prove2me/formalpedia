-- Prove2me | Definitions.hex_1f.hex_14.Def_DynApproxIdx_Main_NativeRankRouting
-- name    : DynApproxIdx_Main_NativeRankRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:34:20.276415+00:00
-- url     : https://prove2.me/theorems/1f14c0a2-f942-587d-8585-044ae13c3c0c
-- title:
--   Native rank navigation and persistent frames for measured-sequence splitting
-- statement:
--   Let a physical balanced signature tree have height $h$. For every representable cut rank, including zero and ranks past the final leaf, a fixed register program returns the exact terminal leaf and residual rank for a sequence split. It records the child slot and original parent address at every level, preserves the old arena, uses at most $14h+1$ bounded command steps and allocates exactly $3h$ words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent ordinal updates of the dynamic signature dictionary and run sequence.

import Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

/-- The selected child, its ordinal and its slot. Slots 0, 1, 2 denote the
first, middle and last child. A binary node only uses slots 0 and 2. -/
structure RankPick where
  tree : Node
  rank : ℕ
  slot : ℕ

def rankChild (n : ℕ) : Node → RankPick
  | t@(.leaf ..) => ⟨t,n,0⟩
  | .two _ _ _ a b => if n≤a.count then ⟨a,n,0⟩ else ⟨b,n-a.count,2⟩
  | .three _ _ _ a b c => if n≤a.count then ⟨a,n,0⟩
      else if n-a.count≤b.count then ⟨b,n-a.count,1⟩ else ⟨c,n-a.count-b.count,2⟩

def innerCell (r k : ℕ) := Expr.load (cell r 6 + Expr.lit k)
def bindRankChoice (ptr : Expr) (slot : ℕ) := Cmd.seq (.set 36 ptr) (.set 37 (.lit slot))
def middleOrLast := Cmd.ifLt (innerCell 38 1) (reg 35)
  (.seq (.set 35 (reg 35-innerCell 38 1)) (bindRankChoice (innerCell 38 6) 2)) (bindRankChoice (innerCell 38 5) 1)
def pastFirstChild := Cmd.ifLt (cell 38 7) 3 (bindRankChoice (cell 38 6) 2) middleOrLast
def chooseRankChild : Cmd := .ifLt (cell 38 1) (reg 35) (.seq (.set 35 (reg 35-cell 38 1)) pastFirstChild)
  (bindRankChoice (cell 38 5) 0)

structure RankRoute where
  focus : Node
  rank : ℕ
  parents : List (Node×ℕ)

def rankRoute : ℕ → Node → ℕ → RankRoute
  | 0,t,n => ⟨t,n,[]⟩
  | h+1,t,n => let ch := rankChild n t; let g := rankRoute h ch.tree ch.rank
                 ⟨g.focus,g.rank,g.parents++[(t,ch.slot)]⟩

def rankStack (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : List (Node×ℕ) → Prop
  | [] => p=0
  | (t,slot)::ts => 128 ≤ p ∧ p+3≤top ∧ m (p+2)=slot ∧ placed B R top m (m (p+1)) (encode t) ∧
      rankStack B R top m (m p) ts

def rankFrameFields : List Expr := [reg 34,reg 38,reg 37]
def pushRankFrame : Cmd := .seq (emitFields 6 0 rankFrameFields)
  (.seq (.set 34 (reg 6)) (.seq (.set 6 (reg 6+3)) (.set 38 (reg 36))))
def rankDescent := Cmd.whileLt 0 (cell 38 0) (.seq chooseRankChild pushRankFrame)
def rankRegs : Finset ℕ := {6,34,35,36,37,38}

def NativeRankRoutingSpec : Prop :=
  (∀ (R B top n h : ℕ) (t : Node) (ps : List (Node×ℕ)) (s : NatState),
    top+3*h<R → t.count<R → n<R → Good orderOps h t → s.mem 6=top → s.mem 35=n →
    placed B R top s.mem (s.mem 38) (encode t) → rankStack B R top s.mem (s.mem 34) ps →
    let route := rankRoute h t n
    ∃ (cost : ℕ) (d : NatState),cost≤14*h+1 ∧ BEval R rankDescent s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+3*h ∧ d.mem 35=route.rank ∧ placed B R (top+3*h) d.mem (d.mem 38) (encode route.focus) ∧
      rankStack B R (top+3*h) d.mem (d.mem 34) (route.parents++ps) ∧
      ∀j,j∉rankRegs → (j<top ∨ top+3*h≤j) → d.mem j=s.mem j) ∧ rankDescent.room

end DynApproxIdx.Main.SignatureArena


