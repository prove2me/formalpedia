-- Prove2me | Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
-- name    : DynApproxIdx_Main_NativeParseInfo
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:21:42.648058+00:00
-- url     : https://prove2.me/theorems/c306d415-1486-5fac-a69f-badcfe683d8f
-- title:
--   Word-register construction of measured parse endpoints in the shared companion plane
-- statement:
--   The leaf and two-child callbacks compute the raw volume, token and parent counts, both canonical endpoint IDs, leading and trailing arities, and partition bits. For a leaf the input is its numeric ID, arity, child spelling width and side bit. For a parent the two previously installed compact child records suffice. Each callback uses at most 32 native operations and touches only nine scratch registers and nine output fields. Its result represents exactly the abstract endpoint summary of the concatenated token sequence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining the parent count, raw coordinates and run endpoints of persistent parse fragments.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_32.hex_99.Def_DynApproxIdx_Main_MeasuredParseEndpoints

namespace DynApproxIdx.Main.NativeParseInfo
open NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

structure Summary where
  count : ℕ
  raw : ℕ
  parents : ℕ
  first : ℕ
  last : ℕ
  leading : ℕ
  trailing : ℕ
  firstSide : ℕ
  lastSide : ℕ

def Summary.words (s : Summary) := [s.count,s.raw,s.parents,s.first,s.last,s.leading,s.trailing,s.firstSide,s.lastSide]
def Bounds (R : ℕ) (s : Summary) := ∀n∈s.words,n<R
def fits (R : ℕ) (a b : Summary) := Bounds R a ∧ Bounds R b ∧ a.count+b.count<R ∧ a.raw+b.raw<R ∧ a.parents+b.parents<R ∧
  a.count+b.leading<R ∧ b.count+a.trailing<R
def leaf (id raw flag : ℕ) : Summary := ⟨1,raw,1,id+1,id+1,1,1,flag,flag⟩
def rebate : Pass → Summary → Summary → ℕ
  | .runs,a,b => if a.last=b.first then 1 else 0
  | .pairs,a,b => if 0<a.lastSide ∧ b.firstSide=0 then 1 else 0
def combine (mode : Pass) (a b : Summary) : Summary :=
  ⟨a.count+b.count,a.raw+b.raw,a.parents+b.parents-rebate mode a b,a.first,b.last,
    if a.leading=a.count ∧ a.first=b.first then a.count+b.leading else a.leading,
    if b.trailing=b.count ∧ b.last=a.last then b.count+a.trailing else b.trailing,a.firstSide,b.lastSide⟩

def flag (op : FragmentPass) (a : ParseSymbol) := match op with | .runs => 0 | .half S => if a∈S then 1 else 0
def kind : FragmentPass → Pass | .runs => .runs | .half _ => .pairs
def encode (op : FragmentPass) (name : ParseSymbol→ℕ) (a : MeasuredParseEndpoints.Info) : Summary :=
  ⟨a.count,a.raw,a.parents,(a.first.map (fun x=>name x+1)).getD 0,(a.last.map (fun x=>name x+1)).getD 0,
    a.leading,a.trailing,(a.first.map (flag op)).getD 0,(a.last.map (flag op)).getD 0⟩

def loadRegisters (r : ℕ) : List Expr → Cmd | [] => .skip | e::es => .seq (.set r e) (loadRegisters (r+1) es)
def leafFields : List Expr := [1,cell 23 3*cell 23 4,1,cell 23 1+1,cell 23 1+1,1,1,cell 23 2-1,cell 23 2-1]
def parentFields : List Expr := [cell 25 10+cell 26 10,cell 25 11+cell 26 11,cell 25 12+cell 26 12,cell 25 13,cell 26 14,
  cell 25 15,cell 26 16,cell 25 17,cell 26 18]
def outputFields : List Expr := [reg 7,reg 8,reg 9,reg 10,reg 11,reg 12,reg 13,reg 14,reg 15]
def install := emitFields 24 10 outputFields
def whenEq (a b : Expr) (c : Cmd) := Cmd.ifLt a b .skip (.ifLt b a .skip c)
def discount := Cmd.set 9 (reg 9-1)
def credit : Pass → Cmd
  | .runs => whenEq (cell 25 14) (cell 26 13) discount
  | .pairs => .ifLt 0 (cell 25 18) (.ifLt 0 (cell 26 17) .skip discount) .skip
def extendLeading := whenEq (cell 25 15) (cell 25 10) (whenEq (cell 25 13) (cell 26 13) (.set 12 (cell 25 10+cell 26 15)))
def extendTrailing := whenEq (cell 26 16) (cell 26 10) (whenEq (cell 26 14) (cell 25 14) (.set 13 (cell 26 10+cell 25 16)))
def leafCmd := Cmd.seq (loadRegisters 7 leafFields) install
def parentCmd (mode : Pass) := Cmd.seq (loadRegisters 7 parentFields) (.seq (credit mode) (.seq extendLeading (.seq extendTrailing install)))

/-- The companion base includes slot zero, which is owned by the shared
postorder visitor. The parse endpoint fields occupy slots 10 through 18. -/
def stored (m : ℕ→ℕ) (p : ℕ) (a : Summary) := wordsAt m (p+10) a.words
def Builds (R dst : ℕ) (cmd : Cmd) (s : NatState) (a : Summary) :=
  ∃ (cost : ℕ) (d : NatState),cost≤32 ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ stored d.mem dst a ∧
    ∀j,(j<7 ∨ 15<j) → (j<dst+10 ∨ dst+19≤j) → d.mem j=s.mem j

def NativeParseInfoSpec : Prop :=
  (∀ (R p dst id arity width side : ℕ) (s : NatState), 128 ≤ p → p+13<R → 128 ≤ dst → dst+19<R →
    id+1<R → arity<R → width<R → arity*width<R → side≤1 →
    s.mem 23=p → s.mem 24=dst → s.mem (p+1)=id → s.mem (p+2)=side+1 → s.mem (p+3)=arity → s.mem (p+4)=width →
    Builds R dst leafCmd s (leaf id (arity*width) side)) ∧
  (∀ (mode : Pass) (R l r dst : ℕ) (a b : Summary) (s : NatState), 128 ≤ l → l+19<R → 128 ≤ r → r+19<R →
    128 ≤ dst → dst+19<R → fits R a b → s.mem 25=l → s.mem 26=r → s.mem 24=dst →
    stored s.mem l a → stored s.mem r b → Builds R dst (parentCmd mode) s (combine mode a b)) ∧
  leafCmd.room ∧ ∀ mode,(parentCmd mode).room

end DynApproxIdx.Main.NativeParseInfo


