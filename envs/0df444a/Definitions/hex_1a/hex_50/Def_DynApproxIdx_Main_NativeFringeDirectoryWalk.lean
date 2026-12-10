-- Prove2me | Definitions.hex_1a.hex_50.Def_DynApproxIdx_Main_NativeFringeDirectoryWalk
-- name    : DynApproxIdx_Main_NativeFringeDirectoryWalk
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:47:42.933313+00:00
-- url     : https://prove2.me/theorems/1a50b38c-67c9-5232-b322-fac0891bb7f0
-- title:
--   Physical substring directory step
-- statement:
--   The step reads the current directory record, chooses its recorded run or pair pass, executes the measured substring transition and width refresh, and advances the cursor by exactly eight words. The outgoing header carries the two fringe counts and both interior coordinates.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Directory-driven substring recompression.

import Definitions.hex_67.hex_ee.Def_DynApproxIdx_Main_NativeFringeDirectory
import Definitions.hex_bd.hex_71.Def_DynApproxIdx_Main_NativeFringeLayerWidthStep

namespace DynApproxIdx.Main.NativeFringeDirectoryWalk
open RangeTree.RAM SignatureArena NativeOrderedLookup NativeParseInfo NativeNumericFormation
open OrderedNameTable NativeFringeLayerController SubstringFringeView NativeFragmentEndpoint NativeFragmentSplit
open RangeTree.RAM.Expr (reg)

def choose :=
  Cmd.ifLt 0 (cell 23 0) (NativeFringeLayerWidthStep.program .pairs) (NativeFringeLayerWidthStep.program .runs)

def advanceCursor := Cmd.set 23 (reg 23+8)
def step := Cmd.seq NativeFringeDirectory.prepare (.seq choose advanceCursor)
def program := Cmd.whileLt (reg 23) (cell 63 11) step

structure Context where
  header : ℕ
  out : ℕ
  stop : ℕ
  width : ℕ

def Cursor (C : Context) (p : ℕ) (s : NatState) :=
  s.mem 23=p ∧ s.mem 63=C.header ∧ s.mem (C.header+11)=C.stop ∧ s.mem (C.header+12)=C.out

def Header (C : Context) (p : ℕ) (v : View) (s : NatState) :=
  Cursor C p s ∧ s.mem (C.header+10)=v.left.length ∧ s.mem (C.header+8)=v.right.length ∧
  s.mem (C.out+1)=v.first ∧ s.mem (C.out+2)=v.stop

def SetupFrame (C : Context) (s d : NatState) :=
  ∀i,i∉NativeFringeDirectory.changed → i≠C.header+1 → i≠C.header+5 → i≠C.header+6 → d.mem i=s.mem i

structure Entry (R : ℕ) (C : Context) (p : ℕ) (a : NativeFringeDirectory.Row) (j : Layer) (s : NatState) : Prop where
  header : Header C p j.view s
  tags : wordsAt s.mem p a.words
  tagFits : ∀n∈a.words,n<R
  next : p+8≤C.stop
  cap : C.stop<R
  headerLow : 128 ≤ C.header
  directory : C.header+13≤p
  outLow : 128 ≤ C.out
  outCap : C.out+3<R
  leftBase : s.mem (C.header+9)=j.lp
  rightBase : s.mem (C.header+7)=j.rp
  inputsFit : j.lp<R ∧ j.rp<R ∧ j.view.left.length<R ∧ j.view.right.length<R ∧ j.view.first<R ∧ j.view.stop<R
  mode : a.mode=kind j.step
  sameHeader : j.work.first.header=C.header
  sameOutput : j.out=C.out
  eligible : ∀ d : NatState,
    NativeFringeDirectory.Prepared d p C.header C.stop C.out a j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop →
    SetupFrame C s d → NativeFringeLayerWidthStep.Valid j R C.width d

def Charge (j : Layer) :=
  192*(NativeFragmentEndpoint.depth j.tree+1)+71+j.work.ticks+3*j.next.fringe+27

def Transition (R : ℕ) (C : Context) (p : ℕ) (a : NativeFringeDirectory.Row) (j : Layer) (s d : NatState) :=
  ∃ (loaded compressed : NatState) (k words : ℕ) (L : List ParseSymbol) (t : Table) (left right : Slab),
    NativeFringeDirectory.Prepared loaded p C.header C.stop C.out a j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop ∧
    SetupFrame C s loaded ∧
    NativeFringeLayerWidthStep.Output j R C.width loaded k words compressed L t left right ∧ Header C (p+8) j.next d ∧
    d=compressed.put 23 (p+8) ∧ compressed.input=s.input ∧ compressed.output=s.output

def SingleSpec := (∀ (R : ℕ) (C : Context) (p : ℕ) (a : NativeFringeDirectory.Row) (j : Layer) (s : NatState),
  Entry R C p a j s → ∃ k d,k≤Charge j ∧ BEval R step s k d ∧ Transition R C p a j s d) ∧ step.room

end DynApproxIdx.Main.NativeFringeDirectoryWalk


