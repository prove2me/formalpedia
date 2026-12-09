-- Prove2me | Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes
-- name    : DynApproxIdx_Main_NativeEditFringes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:26:36.501622+00:00
-- url     : https://prove2.me/theorems/29c7c051-d414-5681-afdf-262c9cc10191
-- title:
--   Physical discovery and materialization of the retained fringes of a parse edit
-- statement:
--   The routine reads the two retained sides of an edit in a shared-recompression level. From those summaries it computes the exact start of the parent patch, the optional left and right canonical IDs, and both external run multiplicities. At most one representative token from each side is materialized in a six-word reserve around the changed middle. Empty trees, edits at either boundary, and clipped ranks are included. Both run and half-compression modes agree with their ordinary lexical definitions. The scans take O(log n) pointer-machine steps on a balanced tree and reuse two constant-size scratch blocks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded fringe materialization in dynamic recompression edits.

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
import Definitions.hex_6a.hex_d4.Def_DynApproxIdx_Main_NativePatchEmission

namespace DynApproxIdx.Main.NativeEditFringes
open NativeNumericFormation NativeParseInfo NativeContextRead SignatureArena RangeTree.RAM MeasuredParseEndpoints NativeRunBoundaries
open RangeTree.RAM.Expr (reg)

def sequence (decode : ℕ→ParseSymbol) (root : Option Bin) := (root.map (word decode)).getD []
def levels (root : Option Bin) := (root.map height).getD 0

def planeAt (R C q : ℕ) (op : FragmentPass) (decode : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (m : ℕ→ℕ) (p : ℕ) : Option Bin→Prop
  | none=>p=0
  | some t=>treeAt R C q (fun a=>numeric op name (word decode a)) m p t

def wire (name : ParseSymbol→ℕ) (f : Option FragmentRow) : Edge := f.map fun r=>(name r.1,r.2-1)
def tag (a : Edge) := (a.map (fun x=>x.1+1)).getD 0
def left (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : Tokens) := wire name (descriptor op true (info op xs))
def right (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : Tokens) := wire name (descriptor op false (info op xs))
def origin (op : FragmentPass) (xs : Tokens) := (info op xs).parents-(descriptor op true (info op xs)).toList.length

def clearLeft := Cmd.seq (.set 48 0) (.set 62 0)
def clearRight := Cmd.seq (.set 49 0) (.set 63 0)
def acceptLeft (amount : Expr) := Cmd.seq (.set 48 (cell 45 14)) (.seq (.set 62 amount) (.set 50 (reg 50-1)))
def acceptRight (amount : Expr) := Cmd.seq (.set 49 (cell 40 13)) (.set 63 amount)
def leftChoice : Pass→Cmd | .runs=>acceptLeft (cell 45 16-1) | .pairs=>.ifLt 0 (cell 45 18) (acceptLeft 0) clearLeft
def rightChoice : Pass→Cmd | .runs=>acceptRight (cell 40 15-1) | .pairs=>.ifLt 0 (cell 40 17) clearRight (acceptRight 0)
def unpackLeft (mode : Pass) := Cmd.ifLt 0 (reg 45) (.seq (.set 50 (cell 45 12)) (leftChoice mode)) (.seq (.set 50 0) clearLeft)
def unpackRight (mode : Pass) := Cmd.ifLt 0 (reg 40) (rightChoice mode) clearRight
def unpack (mode : Pass) := Cmd.seq (unpackLeft mode) (unpackRight mode)

def pairRead (mode : Pass) := Cmd.ifLt 0 (reg 38)
  (.seq (.set 44 (reg 38)) (.seq (.set 41 (NativeContextRead.address 38)) (.seq (.set 47 (cell 41 10-reg 39-reg 47))
  (.seq (.set 40 0) (.seq (NativeContextRead.program mode false) (.seq (.set 45 (reg 40)) (.seq (.set 37 (reg 46))
  (.seq (.set 38 (reg 44)) (.seq (.set 39 (reg 47)) (.seq (.set 40 0) (NativeContextRead.program mode true)))))))))))
  (.seq (.set 45 0) (.set 40 0))
def program (mode : Pass) := Cmd.seq (pairRead mode) (unpack mode)
def unpackRegs : Finset ℕ := {48,49,50,62,63}
def regs := unpackRegs ∪ ({37,44,45,47} : Finset ℕ) ∪ NativeContextRead.scratch

def Record (op : FragmentPass) (name : ParseSymbol→ℕ) (pre suf : Tokens) (d : NatState) :=
  d.mem 48=tag (left op name pre) ∧ d.mem 49=tag (right op name suf) ∧ d.mem 62=extra (left op name pre) ∧
  d.mem 63=extra (right op name suf) ∧ d.mem 50=origin op pre

/-- The selected contexts are the retained sides of the actual edit, including
clipped or empty intervals. Compact run multiplicities are written in the two
registers read directly by the physical patch-emission command. -/
def NativeEditFringesSpec : Prop :=
  (∀ (op : FragmentPass) (R C q u p i n : ℕ) (decode : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Option Bin) (s : NatState),
    let xs:=sequence decode t
    128 ≤ q → q+19 ≤ u → u+19<R → i<R → n<R → s.mem 36=C → s.mem 37=q → s.mem 38=p → s.mem 39=i → s.mem 46=u → s.mem 47=n →
    planeAt R C q op decode name s.mem p t → Budget R name xs →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 96*(levels t+1)+30 ∧ BEval R (program (kind op)) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      Record op name (xs.take i) (xs.drop (i+n)) d ∧
      ∀j,j∉regs → (j<q+10 ∨ q+19 ≤ j) → (j<u+10 ∨ u+19 ≤ j) → d.mem j=s.mem j) ∧ ∀ mode,(program mode).room


def readSlot (r : ℕ) := Expr.load (reg r+reg 55)
def tripleAt (r : ℕ) := emitFields r 0 [reg 55,reg 15,reg 16]
def token (r dst : ℕ) := Cmd.seq (.set 55 (reg r-1)) (.seq (.set 15 (readSlot 51)) (.seq (.set 16 (readSlot 52)) (tripleAt dst)))
def writeLeft := Cmd.ifLt 0 (reg 48) (.seq (.set 58 (reg 58-3)) (token 48 58)) .skip
def writeRight := Cmd.ifLt 0 (reg 49) (.seq (token 49 57) (.set 57 (reg 57+3))) .skip
def surround := Cmd.seq writeLeft writeRight
def fringeRegs : Finset ℕ := {15,16,55,57,58}
def clean (start last addr : ℕ) := addr<start ∨ last ≤ addr

def NativeFringeBufferSpec : Prop :=
  (∀ (R mid wb sb : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (a b : Edge) (xs : List ℕ) (s : NatState),
    let last:=mid+3*xs.length
    131 ≤ mid → last+3<R → 128 ≤ wb → wb<R → 128 ≤ sb → sb<R →
    s.mem 48=tag a → s.mem 49=tag b → s.mem 51=wb → s.mem 52=sb → s.mem 58=mid → s.mem 57=last →
    wordsAt s.mem mid (source w side xs) →
    (∀id∈one a++one b,id+1<R ∧ w id<R ∧ wb+id<R ∧ sb+id<R ∧ clean (mid-3) (last+3) (wb+id) ∧ clean (mid-3) (last+3) (sb+id) ∧
      s.mem (wb+id)=w id ∧ s.mem (sb+id)=(if side id then 1 else 0)) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 16 ∧ BEval R surround s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 58=mid-3*a.toList.length ∧ d.mem 57=last+3*b.toList.length ∧ wordsAt d.mem (d.mem 58) (source w side (narrow a b xs)) ∧
      ∀j,j∉fringeRegs → (j<d.mem 58 ∨ mid ≤ j) → (j<last ∨ d.mem 57 ≤ j) → d.mem j=s.mem j) ∧ surround.room

def NamedFringesSpec : Prop :=
  ∀ (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : Tokens) (vocabulary : List ParseSymbol),
    (∀x∈xs,vocabulary[name x]?=some x) →
    NativePatchEmission.edgeMatches vocabulary (left op name xs) (MeasuredParseEndpoints.descriptor op true (info op xs)) ∧
    NativePatchEmission.edgeMatches vocabulary (right op name xs) (MeasuredParseEndpoints.descriptor op false (info op xs))

end DynApproxIdx.Main.NativeEditFringes


