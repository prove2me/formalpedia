-- Prove2me | Definitions.hex_4c.hex_b3.Def_DynApproxIdx_Main_NativeAnchorRowSplit
-- name    : DynApproxIdx_Main_NativeAnchorRowSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T11:17:17.507291+00:00
-- url     : https://prove2.me/theorems/4cb38a04-44da-5505-b3d9-bb6b31ee7017
-- title:
--   Persistent rank splitting of measured anchor rows
-- statement:
--   Given a measured binary tree of height h and two substring row coordinates, the word RAM constructs a persistent root for the exact requested range. All old records survive. The operation allocates at most 27(h+1) words, takes at most 60(h+1)+10 bounded commands, and returns a tree of height at most 4h+3. Empty trees, empty ranges and ranks beyond the end are covered.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, preparing the global run rows shared with a clipped substring.

import Definitions.hex_03.hex_36.Def_DynApproxIdx_Main_NativeAnchorEdgeBands
namespace DynApproxIdx.Main.NativeAnchorRowSplit
open RangeTree.RAM MeasuredAnchorRAMLookup MeasuredAnchorArena
open RangeTree.RAM.Expr (reg)
abbrev Part := Option Tree
def flat (t : Part) := (t.map contents).getD []
def depth (t : Part) := (t.map height).getD 0
def tally (a : Axis) (t : Part) := (t.map (weight a)).getD 0
def join : Part→Part→Part
  | none,y=>y
  | some x,none=>some x
  | some x,some y=>some (.fork x y)
def separate (a b : Part) (q : ℕ) : Tree→Part×Part
  | .leaf x=>if q<1 then (a,join (some (.leaf x)) b) else (join a (some (.leaf x)),b)
  | .fork l r=>if q<weight .rows l then separate a (join (some r) b) q l
    else separate (join a (some l)) b (q-weight .rows l) r
def split (q : ℕ) : Part→Part×Part
  | none=>(none,none)
  | some t=>separate none none q t
def placedPart (R top : ℕ) (m : ℕ→ℕ) (p : ℕ) : Part→Prop
  | none=>p=0
  | some t=>placed R top m p t
def acc (right : Bool) : ℕ := if right then 54 else 53
def pairArgs (right : Bool) (x : Expr) := if right then Cmd.seq (.set 7 x) (.set 8 (reg 54)) else Cmd.seq (.set 8 x) (.set 7 (reg 53))
def merge (right : Bool) (x : Expr) := Cmd.ifLt 0 (reg (acc right))
  (.seq (pairArgs right x) (cmds [forkCmd,.set (acc right) (reg 6),.set 6 (reg 6+9)])) (.set (acc right) x)
def travel (left : Bool) := Cmd.seq (.set 51 (reg 51-(if left then 0 else field 1)))
  (.seq (merge left (field (if left then 5 else 4))) (.set 50 (field (if left then 4 else 5))))
def descend := Cmd.ifLt (reg 51) (field 1) (travel true) (travel false)
def runBranch := Cmd.whileLt 0 (field 0) descend
def leafStep := Cmd.ifLt (reg 51) 1 (merge true (reg 50)) (merge false (reg 50))
def program := cmds [.set 53 0,.set 54 0,.ifLt 0 (reg 50) (.seq runBranch leafStep) .skip]
def regs : Finset ℕ := {6,7,8,50,51,53,54}
def time (t : Part) := 20*(depth t+1)+4
def words (t : Part) := 9*(depth t+1)
def ShapeSpec : Prop := ∀q t,
  let z:=split q t
  flat z.1=(flat t).take q ∧ flat z.2=(flat t).drop q ∧
  depth z.1 ≤ 2*depth t+1 ∧ depth z.2 ≤ 2*depth t+1
def Natural : Prop := ∀ (R top p q : ℕ) (t : Part) (s : NatState),
  128 ≤ top → top+words t<R → q<R → placedPart R top s.mem p t → s.mem 6=top → s.mem 50=p → s.mem 51=q →
  let z:=split q t
  ∃ k allocated d,k ≤ time t ∧ allocated ≤ words t ∧ BEval R program s k d ∧ d.mem 6=top+allocated ∧
    placedPart R (top+allocated) d.mem (d.mem 53) z.1 ∧ placedPart R (top+allocated) d.mem (d.mem 54) z.2 ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉regs → (j<top ∨ top+allocated ≤ j) → d.mem j=s.mem j
def sectionTree (lo len : ℕ) (t : Part) := (split len (split lo t).2).1
def sectionCmd := cmds [program,.set 50 (reg 54),.set 51 (reg 55),program]
def sectionWords (t : Part) := 27*(depth t+1)
def sectionTime (t : Part) := 60*(depth t+1)+10
def SectionSpec : Prop := ∀ (R top p lo len : ℕ) (t : Part) (s : NatState),
  128 ≤ top → top+sectionWords t<R → lo<R → len<R → placedPart R top s.mem p t →
  s.mem 6=top → s.mem 50=p → s.mem 51=lo → s.mem 55=len →
  let z:=sectionTree lo len t
  ∃ k n d,k ≤ sectionTime t ∧ n ≤ sectionWords t ∧ BEval R sectionCmd s k d ∧ d.mem 6=top+n ∧
    placedPart R (top+n) d.mem (d.mem 53) z ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀j,j∉regs → (j<top ∨ top+n ≤ j) → d.mem j=s.mem j
def LinkSpec : Prop := ∀ (σ w top p lo len : ℕ) (t : Part) (s : NatState),
  let R:=cap σ
  128 ≤ top → top+sectionWords t<R → lo<R → len<R → placedPart R top s.mem p t →
  s.mem 6=top → s.mem 50=p → s.mem 51=lo → s.mem 55=len → 8*(sectionCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  ∀ (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w),c.pc=pc → At P pc (sectionCmd.emit.code pc) → Matches s (view c) →
    ∃ k n,k ≤ (sectionCmd.emit.size+2)*sectionTime t ∧ n ≤ sectionWords t ∧ let d:=DynBrooks.run P ω c k
      d.pc=pc+sectionCmd.emit.size ∧ (d.mem 6).toNat=top+n ∧
      placedPart R (top+n) (fun j=>(d.mem j).toNat) (d.mem 53).toNat (sectionTree lo len t) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉regs → (j<top ∨ top+n ≤ j) → d.mem j=c.mem j) ∧
      (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧ ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i
def MergeSpec : Prop := ∀ (right : Bool) (R top p a : ℕ) (s : NatState) (other : Part) (t : Tree) (x : Expr),
    128 ≤ top → top+9<R → x.small R s.mem → x.eval s.mem=p → s.mem (acc right)=a → s.mem 6=top →
    placed R top s.mem p t → placedPart R top s.mem a other → (∀axis,weight axis t+tally axis other<R) →
    ∃ k n d,k ≤ 14 ∧ n ≤ 9 ∧ BEval R (merge right x) s k d ∧ d.mem 6=top+n ∧
      placedPart R (top+n) d.mem (d.mem (acc right)) (if right then join (some t) other else join other (some t)) ∧
      (∀j,j∉({6,7,8,acc right}:Finset ℕ) → (j<top ∨ top+n ≤ j) → d.mem j=s.mem j) ∧ d.input=s.input ∧ d.output=s.output
end DynApproxIdx.Main.NativeAnchorRowSplit


