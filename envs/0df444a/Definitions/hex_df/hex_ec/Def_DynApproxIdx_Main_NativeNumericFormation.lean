-- Prove2me | Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
-- name    : DynApproxIdx_Main_NativeNumericFormation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:57:50.355592+00:00
-- url     : https://prove2.me/theorems/dfec601b-a71a-5cab-bc84-f76de3783468
-- title:
--   Native construction of compressed rank rows and raw spelling widths
-- statement:
--   Given the canonical identifier, raw spelling width, and current partition bit of each changed token, a fixed register program builds precisely the numeric run-compression or half-compression records in at most 16 steps per token plus one. It preserves the input and both tapes and only writes the occupied scratch records and two cursors. Every six-word record contains the signature operands, the left or child width, and the complete uncompressed spelling width.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, run and half passes over stable integer names.

import Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass
import Definitions.hex_54.hex_cc.Def_DynApproxIdx_Main_NativePersistentIntern

namespace DynApproxIdx.Main.NativeNumericFormation
open NumericParsePass NativeOrderedLookup SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

inductive Pass where | runs | pairs

def items (mode : Pass) (side : ℕ → Bool) (xs : List ℕ) : List Item :=
  match mode with | .runs => runItems xs | .pairs => halfItems side xs

def triple (width : ℕ → ℕ) (side : ℕ → Bool) (x : ℕ) : List ℕ :=
  [x,width x,if side x then 1 else 0]

/-- Retained IDs use opcode 3. The other opcodes agree with the radix
digits of the globally interned signature. Field 3 is the child or left
spelling width, field 4 is the resulting spelling width, and field 5 is
reserved for the canonical ID delivered by interning. -/
def descriptor (width : ℕ → ℕ) : Item → List ℕ
  | .keep x => [3,x,0,width x,width x,0]
  | .make (.power x n) => [1,x,n,width x,n*width x,0]
  | .make (.pair x y) => [2,x,y,width x,width x+width y,0]
  | .make (.letter x) => [0,x,0,1,1,0]

def wordsAt (m : ℕ → ℕ) (p : ℕ) (xs : List ℕ) := ∀ i, i<xs.length → m (p+i)=xs[i]!

def source (width : ℕ → ℕ) (side : ℕ → Bool) (xs : List ℕ) := xs.flatMap (triple width side)
def records (width : ℕ → ℕ) (xs : List Item) := xs.flatMap (descriptor width)
def mass (width : ℕ → ℕ) (xs : List ℕ) := (xs.map width).sum

def keepFields : List Expr := [3,cell 57 0,0,cell 57 1,cell 57 1,0]
def runFields : List Expr := [1,cell 57 0,1,cell 57 1,cell 57 1,0]
def pairFields : List Expr := [2,cell 57 0,cell 57 3,cell 57 1,cell 57 1+cell 57 4,0]
def prepend (ls : List Expr) := Cmd.seq (.set 59 (reg 59-6)) (emitFields 59 0 ls)
def growRun := Cmd.seq (.store (pointer 59 2) (cell 59 2+1)) (.store (pointer 59 4) (cell 59 4+cell 57 1))
def runStep := Cmd.ifLt (reg 59) (reg 60)
  (.ifLt (cell 57 0) (cell 59 1) (prepend runFields)
     (.ifLt (cell 59 1) (cell 57 0) (prepend runFields) growRun)) (prepend runFields)
def pairStep := Cmd.ifLt 0 (cell 57 2)
  (.ifLt (reg 59) (reg 60) (.ifLt 0 (cell 57 5) (prepend keepFields) (emitFields 59 0 pairFields)) (prepend keepFields))
  (prepend keepFields)

def step : Pass → Cmd | .runs => runStep | .pairs => pairStep
def program (mode : Pass) := Cmd.whileLt (reg 58) (reg 57) (.seq (.set 57 (reg 57-3)) (step mode))

/-- The scan runs right to left. Source tokens are three words and destination
records are six words. Its caller supplies disjoint scratch arrays above the
persistent index. The routine never allocates persistent records. -/
def NativeFormationSpec : Prop :=
  (∀ (mode : Pass) (R src last : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (xs : List ℕ) (s : NatState),
    128 ≤ src → src+9*xs.length≤last → last<R → mass width xs<R → (∀ x∈xs,x<R) →
    s.mem 58=src → s.mem 57=src+3*xs.length → s.mem 59=last → s.mem 60=last →
    wordsAt s.mem src (source width side xs) →
    ∃ (cost : ℕ) (d : NatState),cost≤16*xs.length+1 ∧ BEval R (program mode) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 57=src ∧
      d.mem 59+6*(items mode side xs).length=last ∧ wordsAt d.mem (d.mem 59) (records width (items mode side xs)) ∧
      ∀ j,j≠57 → j≠59 → (j<d.mem 59 ∨ last≤j) → d.mem j=s.mem j) ∧ ∀ mode,(program mode).room

end DynApproxIdx.Main.NativeNumericFormation


