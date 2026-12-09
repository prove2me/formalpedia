-- Prove2me | Definitions.hex_af.hex_0d.Def_DynApproxIdx_Main_NativeRankSplit
-- name    : DynApproxIdx_Main_NativeRankSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:39:59.635214+00:00
-- url     : https://prove2.me/theorems/af0d27e0-3257-56ac-95a3-e5ab5c9079ec
-- title:
--   Persistent native sequence division and nullable concatenation on ordered signature records
-- statement:
--   Let a balanced persistent signature tree have height $h$ and let $n$ be any representable ordinal. The fixed native split returns exactly the two trees specified by the measured-sequence split, including null results. Writing $C$ for its abstract split charge, the program takes at most $14h+187C+6$ native steps and allocates at most $3h+123C$ words. Both outputs are balanced and their populations add to the input population. A companion native call concatenates nullable roots and may return the answer in either source register.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path updates on the balanced sequence and signature dictionary.

import Definitions.hex_1f.hex_14.Def_DynApproxIdx_Main_NativeRankRouting
import Definitions.hex_c4.hex_d6.Def_DynApproxIdx_Main_NativeBalancedSpineJoin

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

def optionPlaced (B R top : ℕ) (s : NatState) (r : ℕ) : Table → Prop
  | none => s.mem r=0
  | some t => placed B R top s.mem (s.mem r) (encode t)
def optCount (s : Table) := (s.map Tree.count).getD 0

def nativeCat : Cmd := .ifLt 0 (reg 30) (.ifLt 0 (reg 31) nativeJoin (.set 20 (reg 30))) (.set 20 (reg 31))
/-- Operand and result slots may coincide and may alias the same tree. -/
def catCall (a b dst : ℕ) : Cmd := .seq (.set 30 (reg a)) (.seq (.set 31 (reg b)) (.seq nativeCat (.set dst (reg 20))))
def callRegisters (dst : ℕ) := insert dst (insert 30 (insert 31 joinWorkRegs))

def floorLeaves (n : ℕ) (x : Node) : Table×Table := if n=0 then (none,some x) else (some x,none)
def fringeProgram := Cmd.ifLt 0 (reg 35) (.seq (.set 40 (reg 38)) (.set 41 0)) (.seq (.set 40 0) (.set 41 (reg 38)))

def mergeCut (t : Node) (i : ℕ) (z : Table×Table) : Table×Table :=
  match t with
  | .leaf .. => z
  | .two _ _ _ a b => if i=0 then (z.1,cat orderOps z.2 (some b)) else (cat orderOps (some a) z.1,z.2)
  | .three _ _ _ a b c => if i=0 then (z.1,cat orderOps z.2 (some (pair orderOps b c)))
      else if i=1 then (cat orderOps (some a) z.1,cat orderOps z.2 (some c))
      else (cat orderOps (some (pair orderOps a b)) z.1,z.2)

def mergeCharge (t : Node) (i : ℕ) (z : Table×Table) : ℕ :=
  match t with
  | .leaf .. => 1
  | .two _ _ _ a b => 1+(if i=0 then joinCost z.2 (some b) else joinCost (some a) z.1)
  | .three _ _ _ a b c => 1+(if i=0 then joinCost z.2 (some (pair orderOps b c))
      else if i=1 then joinCost (some a) z.1+joinCost z.2 (some c) else joinCost (some (pair orderOps a b)) z.1)

/-- The extra right child of a physical three-node is already the binary pair
of its last two children. Only its first two children need a fresh pair when
the cut uses its final slot. -/
inductive ChildView | left | right | middle | last

def ChildView.expr : ChildView → Expr
  | .left => cell 38 5 | .right => cell 38 6 | .middle => innerCell 38 5 | .last => innerCell 38 6

def ChildView.value : ChildView → Node → Option Node
  | .left,.two _ _ _ a _ | .left,.three _ _ _ a _ _ => some a
  | .right,.two _ _ _ _ b => some b
  | .right,.three _ _ _ _ b c => some (pair orderOps b c)
  | .middle,.three _ _ _ _ b _ => some b
  | .last,.three _ _ _ _ _ c => some c
  | _,_ => none

inductive SplitAction | project (child : ChildView) (dst : ℕ) | append (a b dst : ℕ)
abbrev SplitTable := ℕ → Option Table

def SplitAction.dest : SplitAction → ℕ | .project _ d | .append _ _ d => d

def SplitAction.next (t : Node) (T : SplitTable) (i : SplitAction) : SplitTable := Function.update T i.dest <|
  match i with
  | .project c _ => (c.value t).map some
  | .append a b _ => do return cat orderOps (←T a) (←T b)

def SplitAction.bill (T : SplitTable) : SplitAction → ℕ
  | .project .. => 1
  | .append a b _ => joinCost ((T a).getD none) ((T b).getD none)

def SplitAction.valid (R : ℕ) (t : Node) (T : SplitTable) (i : SplitAction) : Prop :=
  (40 ≤ i.dest ∧ i.dest<64) ∧ match i with
  | .project c _ => (c.value t).isSome
  | .append a b _ => (40≤a ∧ a<64) ∧ (40≤b ∧ b<64) ∧ ∃ x y,T a=some x ∧ T b=some y ∧ optCount x+optCount y<R

def SplitAction.emit : SplitAction → Cmd
  | .project c d => .set d c.expr | .append a b d => catCall a b d

namespace SplitPlan

def emit : List SplitAction → Cmd | [] => .skip | i::is => .seq i.emit (emit is)
def run (t : Node) (T : SplitTable) : List SplitAction → SplitTable | [] => T | i::is => run t (i.next t T) is
def valid (R : ℕ) (t : Node) (T : SplitTable) : List SplitAction → Prop
  | [] => True | i::is => i.valid R t T ∧ valid R t (i.next t T) is

def bill (t : Node) (T : SplitTable) : List SplitAction → ℕ
  | [] => 0 | i::is => i.bill T+bill t (i.next t T) is

def rightCut : List SplitAction := [.project .right 42,.append 41 42 41]
def leftCut : List SplitAction := [.project .left 42,.append 42 40 40]
def middleCut : List SplitAction := [.project .left 42,.project .last 43,.append 42 40 40,.append 41 43 41]
def lastCut : List SplitAction := [.project .left 42,.project .middle 43,.append 42 43 42,.append 42 40 40]
end SplitPlan

def splitParent := Cmd.ifLt (reg 37) 1 (SplitPlan.emit SplitPlan.rightCut)
  (.ifLt (cell 38 7) 3 (SplitPlan.emit SplitPlan.leftCut)
    (.ifLt (reg 37) 2 (SplitPlan.emit SplitPlan.middleCut) (SplitPlan.emit SplitPlan.lastCut)))
def splitPop := Cmd.seq (.set 38 (.load (reg 34+1))) (.seq (.set 37 (.load (reg 34+2)))
  (.seq (.set 34 (.load (reg 34))) splitParent))
def splitAscent := Cmd.whileLt 0 (reg 34) splitPop
def nativeSplit := Cmd.seq (.set 34 0) (.seq rankDescent (.seq fringeProgram splitAscent))
def splitRegisters := insert 30 (insert 31 (insert 34 (insert 35 (insert 36 (insert 37 (insert 38 (insert 40 (insert 41 (insert 42 (insert 43 joinWorkRegs))))))))))

/-- The rank in register 35 is split out of the balanced tree in register 38.
Null pointers represent the empty left or right result. The output registers
are 40 and 41; both fragments have exactly the shapes of measured split. -/
def NativeRankSplitSpec : Prop :=
  (∀ (R B top n h : ℕ) (t : Node) (s : NatState), B<R → top+3*h+123*splitCost orderOps t n<R → t.count<R → n<R →
    Good orderOps h t → s.mem 6=top → s.mem 35=n → placed B R top s.mem (s.mem 38) (encode t) →
    let cut:=split orderOps t n
    ∃ (cost words : ℕ) (d : NatState),cost≤14*h+187*splitCost orderOps t n+6 ∧ words≤3*h+123*splitCost orderOps t n ∧
      BEval R nativeSplit s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      optionPlaced B R (top+words) d 40 cut.1 ∧ optionPlaced B R (top+words) d 41 cut.2 ∧
      Sound orderOps cut.1 ∧ Sound orderOps cut.2 ∧ optCount cut.1+optCount cut.2=t.count ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeSplit.room

/-- A caller can concatenate any two nullable immutable roots from high
registers; the output may reuse either operand register. -/
def NativeOptionalAppendSpec : Prop :=
  (∀ (R B top l r dst : ℕ) (a b : Table) (s : NatState), 38≤l → l<64 → 38≤r → r<64 → 38≤dst → dst<64 →
    B<R → 128 ≤ top → top+41*joinCost a b<R → optCount a+optCount b<R → Sound orderOps a → Sound orderOps b →
    s.mem 6=top → optionPlaced B R top s l a → optionPlaced B R top s r b →
    ∃ (cost words : ℕ) (d : NatState),cost≤60*joinCost a b ∧ words≤41*joinCost a b ∧ BEval R (catCall l r dst) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d dst (cat orderOps a b) ∧
      Sound orderOps (cat orderOps a b) ∧ ∀j,j∉callRegisters dst → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀ (a b : Table), Sound orderOps a → Sound orderOps b → optCount (cat orderOps a b)=optCount a+optCount b) ∧
  (∀ (a b dst : ℕ),dst<64 → (catCall a b dst).room)

end DynApproxIdx.Main.SignatureArena


