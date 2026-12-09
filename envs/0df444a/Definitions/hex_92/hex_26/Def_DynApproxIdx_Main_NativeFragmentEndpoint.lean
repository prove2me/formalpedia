-- Prove2me | Definitions.hex_92.hex_26.Def_DynApproxIdx_Main_NativeFragmentEndpoint
-- name    : DynApproxIdx_Main_NativeFragmentEndpoint
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:18:15.635217+00:00
-- url     : https://prove2.me/theorems/92267dc5-ad78-5044-940e-413af374fad0
-- title:
--   Persistent parse fragment endpoint on the native word RAM
-- statement:
--   The linked program reads a persistent balanced parse row and its stored numeric summaries. For either end of a fragment and either compression mode it returns the canonical symbol identifier, the exact number of withheld tokens, and the next-row cut. It uses two measured tree paths and a reusable nine-word patch. Its instruction bound is a fixed constant times the tree height plus one, and it preserves all unrelated memory, input and output and consumes no random bits. The empty level is included.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: canonical fragment comparison and the LCE queries on bounded search windows. This lemma realizes a level endpoint of the comparison on the persistent numeric parse.

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead

namespace DynApproxIdx.Main.NativeFragmentEndpoint
open DynBrooks NativeContextRead NativeParseInfo NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def nameWord (name:ParseSymbol→ℕ) : Option FragmentRow→ℕ×ℕ
  | none => (0,0)
  | some (s,n) => (name s+1,n)

def descriptor (rev:Bool) (op:FragmentPass) (xs:List ParseSymbol) (i:ℕ) :=
  if rev then (clipFragmentEnd op true (xs.take i).reverse).1 else (clipFragmentEnd op false (xs.drop i)).1

def cut (rev:Bool) (op:FragmentPass) (xs:List ParseSymbol) (i:ℕ) :=
  if rev then lookupRightCut op xs i else lookupLeftCut op xs i

def block (r:ℕ) (x:Expr) (s:ℕ) (y:Expr) := Cmd.seq (.set r x) (.set s y)

def setEdge (rev:Bool) (arity:Expr) := block 47 (cell 40 (if rev then 14 else 13)) 48 arity

def readEdge (mode:Pass) (rev:Bool) := Cmd.ifLt 0 (reg 40)
  (match mode with
   | .runs => setEdge rev (cell 40 (if rev then 16 else 15))
   | .pairs => if rev then .ifLt 0 (cell 40 18) (setEdge rev 1) (block 47 0 48 0)
     else .ifLt (cell 40 17) 1 (setEdge rev 1) (block 47 0 48 0))
  (block 47 0 48 0)

def invoke (mode:Pass) (rev:Bool) (amount:Expr) := Cmd.seq (.set 38 (reg 44))
  (.seq (.set 39 amount) (.seq (.set 40 0) (NativeContextRead.program mode rev)))

/-- Roots are addressed directly in the persistent parse. Registers 36 and 37
hold the companion plane and temporary record, 44 the root, 45 the cut and 46
the row length. Registers 47, 48, and 49 return a nonzero symbol identifier,
the number of withheld row tokens and the compressed parent coordinate. -/
def program (mode:Pass) (rev:Bool) := Cmd.seq
  (invoke mode (!rev) (if rev then reg 45 else reg 46-reg 45))
  (.seq (readEdge mode rev) (.seq (invoke mode false (if rev then reg 45-reg 48 else reg 45+reg 48))
    (.ifLt 0 (reg 40) (.set 49 (cell 40 12)) (.set 49 0))))

def scratch := NativeContextRead.scratch ∪ ([47,48,49]:List ℕ).toFinset

/-- An empty level has no root and responds with three zero words. The supervisor
can use the same test for an empty terminal row. -/
def withEmpty (mode:Pass) (rev:Bool) := Cmd.ifLt 0 (reg 46) (program mode rev)
  (.seq (block 47 0 48 0) (.set 49 0))

def Frontier (R C q : ℕ) (op:FragmentPass) (decode:ℕ→ParseSymbol) (name:ParseSymbol→ℕ) (m:ℕ→ℕ) (p:ℕ) :
    Option Bin→Prop
  | none=>True
  | some t=>treeAt R C q (fun a=>numeric op name (word decode a)) m p t ∧ Budget R name (word decode t)

def words (decode:ℕ→ParseSymbol) (t:Option Bin) := t.elim [] (word decode)
def depth (t:Option Bin) := t.elim 0 height

def NativeEndpointSpec : Prop :=
  (∀ (op:FragmentPass) (rev:Bool) (R C q p i:ℕ) (decode:ℕ→ParseSymbol) (name:ParseSymbol→ℕ) (t:Option Bin) (s:NatState),
    let xs:=words decode t;let cmd:=withEmpty (kind op) rev;let out:=nameWord name (descriptor rev op xs i)
    128 ≤ q → q+19<R → i ≤ xs.length → s.mem 36=C → s.mem 37=q → s.mem 44=p → s.mem 45=i → s.mem 46=xs.length →
    Frontier R C q op decode name s.mem p t →
    ∃ (cost:ℕ) (d:NatState),cost ≤ 96*(depth t+1)+20 ∧ BEval R cmd s cost d ∧
      d.mem 47=out.1 ∧ d.mem 48=out.2 ∧ d.mem 49=cut rev op xs i ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j) ∧
  ∀ mode rev,(withEmpty mode rev).room

def LinkedEndpointSpec : Prop :=
  ∀ (op:FragmentPass) (rev:Bool) (σ w C q p i:ℕ) (decode:ℕ→ParseSymbol) (name:ParseSymbol→ℕ)
     (t:Option Bin) (s:NatState),
    let xs:=words decode t;let cmd:=withEmpty (kind op) rev;let out:=nameWord name (descriptor rev op xs i)
    128 ≤ q → q+19<cap σ → i ≤ xs.length → s.mem 36=C → s.mem 37=q → s.mem 44=p → s.mem 45=i → s.mem 46=xs.length →
    Frontier (cap σ) C q op decode name s.mem p t → (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w →
    ∀ (P:DynBrooks.Program) (η:ℕ→BitVec w) (pc:ℕ) (c:DynBrooks.Config w),c.pc=pc → At P pc (cmd.emit.code pc) → Matches s (view c) →
    ∃ a,a ≤ (cmd.emit.size+2)*(96*(depth t+1)+20) ∧ let d:=run P η c a
      d.pc=pc+cmd.emit.size ∧ (d.mem 47).toNat=out.1 ∧ (d.mem 48).toNat=out.2 ∧ (d.mem 49).toNat=cut rev op xs i ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j∉scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=c.mem j) ∧
      (∀b<a,¬IsCompleted P (run P η c b)) ∧ ∀b ≤ a,(run P η c b).coinPos=c.coinPos ∧ usedCells (run P η c b) ≤ usedCells c+b

end DynApproxIdx.Main.NativeFragmentEndpoint


