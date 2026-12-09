-- Prove2me | Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
-- name    : DynApproxIdx_Main_NativeContextRead
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:13:30.727978+00:00
-- url     : https://prove2.me/theorems/737ca51d-d089-5919-bafb-3d4d81ba603d
-- title:
--   Word-RAM prefix and suffix read for the retained contexts of a parse edit
-- statement:
--   For either shared-recompression pass, a rank descent returns the exact measured prefix or suffix containing the requested number of tokens. The result includes its input length, raw spelling length, number of compressed parents, boundary IDs and side bits, and both endpoint run lengths. Empty selections return a null pointer. The run takes at most 48 instructions per binary tree level plus a constant. It uses one reusable nine-word buffer and preserves the source tree, companion plane and external tapes. All intermediate numerical bounds follow from the number of source tokens, their total raw spelling length and the range of their names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local recompression edit propagation on measured sequence trees.

import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo

namespace DynApproxIdx.Main.NativeContextRead
open NativeNumericFormation NativeParseInfo SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def size : Bin→ℕ | .tip .. => 1 | .fork _ a b => size a+size b
def height : Bin→ℕ | .tip .. => 0 | .fork _ a b => 1+max (height a) (height b)
def base (C p : ℕ) := C+32*p

def first {α : Type} (rev : Bool) (x y : α) := if rev then y else x
def add (mode : Pass) (rev : Bool) (acc : Option Summary) (a : Summary) : Option Summary :=
  some (match acc with | none=>a | some b=>combine mode (first rev b a) (first rev a b))
def safe (_mode : Pass) (rev : Bool) (R : ℕ) (acc : Option Summary) (a : Summary) :=
  match acc with | none=>True | some b=>fits R (first rev b a) (first rev a b)

/-- The selected complete subtrees occur in the order encountered from the chosen end. -/
def groups {α : Type} (rev : Bool) (measure : Bin→α) : Bin→ℕ→List α
  | t@(.tip ..),n => if n=0 then [] else [measure t]
  | t@(.fork _ a b),n =>
    if n=0 then [] else if size t ≤ n then [measure t] else
      if n ≤ size (first rev a b) then first rev (groups rev measure a n) (groups rev measure b n) else
        measure (first rev a b)::first rev (groups rev measure b (n-size a)) (groups rev measure a (n-size b))

def result (mode : Pass) (rev : Bool) (xs : List Summary) (acc : Option Summary) := xs.foldl (add mode rev) acc
def enough (mode : Pass) (rev : Bool) (R : ℕ) : List Summary→Option Summary→Prop
  | [],_=>True
  | x::xs,a=>safe mode rev R a x ∧ enough mode rev R xs (add mode rev a x)

def treeAt (R C q : ℕ) (measure : Bin→Summary) (m : ℕ→ℕ) (p : ℕ) (t : Bin) : Prop :=
  128≤p ∧ p+7≤q ∧ 128≤base C p ∧ base C p+19≤q ∧ stored m (base C p) (measure t) ∧
  (measure t).count=size t ∧ size t<R ∧ match t with
  | .tip ..=>True
  | .fork _ a b=>treeAt R C q measure m (m (p+5)) a ∧ treeAt R C q measure m (m (p+6)) b

def accumulator (R q : ℕ) (m : ℕ→ℕ) (p : ℕ) : Option Summary→Prop
  | none=>p=0
  | some a=>128≤p ∧ p+19<R ∧ stored m p a ∧ (p=q ∨ p+19≤q)

def scratch := ([7,8,9,10,11,12,13,14,15,24,25,26,38,39,40,41,43] : List ℕ).toFinset
def address (r : ℕ) := reg 36+32*reg r
def absorb (mode : Pass) (rev : Bool) := Cmd.ifLt 0 (reg 40)
  (.seq (.set 25 (reg (first rev 40 41))) (.seq (.set 26 (reg (first rev 41 40))) (.seq (.set 24 (reg 37))
    (.seq (parentCmd mode) (.set 40 (reg 37)))))) (.set 40 (reg 41))
def step (mode : Pass) (rev : Bool) := Cmd.seq (.set 41 (address 38)) (.ifLt (reg 39) (cell 41 10)
  (.seq (.set 43 (cell 38 (first rev 5 6))) (.seq (.set 41 (address 43)) (.ifLt (cell 41 10) (reg 39)
    (.seq (absorb mode rev) (.seq (.set 39 (reg 39-cell 41 10)) (.set 38 (cell 38 (first rev 6 5)))))
    (.set 38 (reg 43)))))
  (.seq (absorb mode rev) (.set 39 0)))
def program (mode : Pass) (rev : Bool) := Cmd.whileLt 0 (reg 39) (step mode rev)

/-- A rank descent adds complete siblings to the accumulated prefix or suffix. It
may return an existing companion, and reuses a single nine-word temporary block. -/
def NativeContextReadSpec : Prop :=
  (∀ (mode : Pass) (rev : Bool) (R C q p n : ℕ) (measure : Bin→Summary) (t : Bin) (s : NatState) (a : Option Summary),
    128≤q → q+19<R → n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=n →
    treeAt R C q measure s.mem p t → accumulator R q s.mem (s.mem 40) a → enough mode rev R (groups rev measure t n) a →
    ∃ (cost : ℕ) (d : NatState),cost≤48*(height t+1)+1 ∧ BEval R (program mode rev) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 39=0 ∧ accumulator R q d.mem (d.mem 40) (result mode rev (groups rev measure t n) a) ∧
      ∀j,j∉scratch → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j) ∧ ∀ mode rev,(program mode rev).room


def word (decode : ℕ→ParseSymbol) : Bin→List ParseSymbol
  | .tip _ id=>[decode id]
  | .fork _ a b=>word decode a++word decode b
def slice (rev : Bool) (xs : List ParseSymbol) (n : ℕ) := if rev then xs.drop (xs.length-n) else xs.take n
def numeric (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) :=
  encode op name (MeasuredParseEndpoints.info op xs)
def optionalSummary (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) : Option Summary :=
  if xs=[] then none else some (numeric op name xs)
structure Budget (R : ℕ) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) : Prop where
  count : xs.length<R
  raw : (fragmentSpelling xs).length<R
  names : ∀u∈xs,name u+1<R
  faithful : ∀u∈xs,∀v∈xs,name u=name v → u=v

/-- The selected cached row encodes the exact context retained on one side of
an edit. All additions fit from the count and total raw spelling size. -/
def SemanticContextReadSpec : Prop :=
  ∀ (op : FragmentPass) (rev : Bool) (R C q p n : ℕ) (decode : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (s : NatState),
    128 ≤ q → q+19<R → n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=n → s.mem 40=0 →
    treeAt R C q (fun a=>numeric op name (word decode a)) s.mem p t → Budget R name (word decode t) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 48*(height t+1)+1 ∧ BEval R (program (kind op) rev) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 39=0 ∧ accumulator R q d.mem (d.mem 40) (optionalSummary op name (slice rev (word decode t) n)) ∧
      ∀j,j∉scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j

end DynApproxIdx.Main.NativeContextRead


