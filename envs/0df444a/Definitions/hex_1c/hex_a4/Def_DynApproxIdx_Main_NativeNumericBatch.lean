-- Prove2me | Definitions.hex_1c.hex_a4.Def_DynApproxIdx_Main_NativeNumericBatch
-- name    : DynApproxIdx_Main_NativeNumericBatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:02:55.936239+00:00
-- url     : https://prove2.me/theorems/1ca4ee18-8edf-5e76-a31d-7834422346ef
-- title:
--   Persistent word-RAM name installation in compact numeric parse rows
-- statement:
--   The fixed register loop processes a contiguous range of six-word parse records. Retained handles pass through verbatim. Each constructor reads its three radix digits, runs the persistent name interner and installs the updated root. Its outputs are the complete compact records including canonical IDs, the exact final pack table, and preserved validity. With N the original population plus the record count, work and permanent allocation are at most logarithmic-squared in N per record.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, executing a local numeric recompression pass on a word RAM.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeNumericBatch
open OrderedNameTable MeasuredSequence NumericParsePass NativeNumericFormation SignatureArena NativeOrderedLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def ready (B : ℕ) : Item → Prop | .keep x => x<B | .make k => below B k
def filled (w : ℕ→ℕ) (x : Item) (id : ℕ) := (descriptor w x).take 5++[id]
def named (w : ℕ→ℕ) (t : Table) : List Item → List ℕ
  | [] => []
  | x::xs => let a:=NumericParsePass.put t x; filled w x a.1++named w a.2 xs

def logBound (N : ℕ) := Nat.log 2 (N+2)+1
def wordCharge (N : ℕ) := 1120*(logBound N)^2
def stepCharge (N : ℕ) := 1800*(logBound N)^2+12
def fillRegs := insert 50 (insert 59 internRegs)

def makeName := Cmd.seq (.set 7 (cell 59 0)) (.seq (.set 8 (cell 59 1)) (.seq (.set 9 (cell 59 2))
  (.seq nativeIntern (.set 50 (reg 54)))))
def chooseName := Cmd.ifLt (cell 59 0) 3 makeName (.set 56 (cell 59 1))
def finish := Cmd.seq (.store (pointer 59 5) (reg 56)) (.set 59 (reg 59+6))
def fill := Cmd.whileLt (reg 59) (reg 60) (.seq chooseName finish)

/-- Consecutive descriptors are consumed from left to right, interning new
signature keys into a shared persistent table. The output name occupies
only the sixth word of each scratch descriptor. -/
def NativeNumericBatchSpec : Prop :=
  (∀ (R B top q : ℕ) (width : ℕ→ℕ) (t : Table) (xs : List Item) (s : NatState),
    let N:=count t+xs.length
    B^3<R → B<R → 128 ≤ top → top+wordCharge N*xs.length<q → q+6*xs.length<R → N+1<R → valid t →
    (∀x∈xs,ready B x) → s.mem 1=B → s.mem 6=top → s.mem 59=q → s.mem 60=q+6*xs.length →
    optionPlaced B R top s 50 t → wordsAt s.mem q (records width xs) →
    ∃ (cost words : ℕ) (d : NatState),cost≤ stepCharge N*xs.length+1 ∧ words≤wordCharge N*xs.length ∧ BEval R fill s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 59=q+6*xs.length ∧
      optionPlaced B R (top+words) d 50 (pack t xs).2 ∧ valid (pack t xs).2 ∧ wordsAt d.mem q (named width t xs) ∧
      ∀ j,j∉fillRegs → (j<top ∨ top+words≤j) → (j<q ∨ q+6*xs.length≤j) → d.mem j=s.mem j) ∧ fill.room

end DynApproxIdx.Main.NativeNumericBatch


