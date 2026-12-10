-- Prove2me | Definitions.hex_5f.hex_06.Def_DynApproxIdx_Main_NativeCatalogSliceBatch
-- name    : DynApproxIdx_Main_NativeCatalogSliceBatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:36:33.096121+00:00
-- url     : https://prove2.me/theorems/5f062612-b9a5-5d24-99c4-f549f9b08a01
-- title:
--   Append bounded windows from a physical catalog-slice task table
-- statement:
--   The RAM reads the source pointer and interval of each task, appends the compact slice descriptors, and returns the total number written.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow

namespace DynApproxIdx.Main.NativeCatalogSliceBatch
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice (Slice words)
open NativeCatalogSliceWindow (data extent window)
open NativeAnchorKeyCompare (endpoint)
open NativeNumericFormation (wordsAt)

structure Task where
  src : ℕ
  slices : List Slice
  lo : ℕ
  hi : ℕ

def fields (t : Task) := [t.src,t.slices.length,t.lo,t.hi]
def taskData (tasks : List Task) := tasks.flatMap fields
def capacity (tasks : List Task) := (tasks.map fun t => t.slices.length).sum
def result (back : Bool) (tasks : List Task) :=
  tasks.flatMap fun t=>window back t.slices t.lo t.hi

def init := cmds [.set 11 0,.set 12 0]
def field (k : ℕ) := Expr.load (reg 8+4*reg 11+Expr.lit k)
def setup := cmds [.set 0 (field 0),.set 1 (field 1),.set 2 (field 2),.set 3 (field 3),.set 4 (reg 10+6*reg 12)]
def advance := cmds [.set 12 (reg 12+reg 7),incr 11]
def step (back : Bool) := Cmd.seq setup (.seq (NativeCatalogSliceWindow.program back) advance)
def loop (back : Bool) := Cmd.whileLt (reg 11) (reg 9) (step back)
def program (back : Bool) := Cmd.seq init (loop back)

structure Live (back : Bool) (R dst n : ℕ) (s : NatState) (t : Task) : Prop where
  srcLo : 128 ≤ t.src
  srcHi : t.src+6*t.slices.length < R
  ends : t.lo ≤ t.hi ∧ t.hi < R
  extentFit : extent t.slices < R
  apart : t.src+6*t.slices.length ≤ dst ∨ dst+6*n ≤ t.src
  rows : wordsAt s.mem t.src (data t.slices)
  slices : ∀x∈t.slices,endpoint back x.doc.word.length x.start x.size ∧ x.doc.word.length < R ∧ (∀j∈words x,j < R)

structure Input (back : Bool) (R table dst : ℕ) (tasks : List Task) (s : NatState) : Prop where
  tableLo : 128 ≤ table
  tableHi : table+4*tasks.length < R
  dstLo : 128 ≤ dst
  dstHi : dst+6*capacity tasks < R
  apart : table+4*tasks.length ≤ dst ∨ dst+6*capacity tasks ≤ table
  tableRows : wordsAt s.mem table (taskData tasks)
  sources : ∀t∈tasks,Live back R dst (capacity tasks) s t
  registers : s.mem 8=table ∧ s.mem 9=tasks.length ∧ s.mem 10=dst

def scratch := ([0,1,2,3,4,11,12] : List ℕ).toFinset ∪ NativeCatalogSliceWindow.scratch
def Frame (dst n : ℕ) (s d : NatState) : Prop :=
  ∀j,j∉scratch → (j < dst ∨ dst+6*n ≤ j) → d.mem j=s.mem j

def Physical : Prop :=
  (∀ (back : Bool) (R table dst : ℕ) (tasks : List Task) (s : NatState),Input back R table dst tasks s →
    let out:=result back tasks
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*capacity tasks+12*tasks.length+3 ∧ BEval R (program back) s cost d ∧
      wordsAt d.mem dst (data out) ∧ d.mem 12=out.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame dst (capacity tasks) s d) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeCatalogSliceBatch


