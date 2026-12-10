-- Prove2me | Definitions.hex_80.hex_58.Def_DynApproxIdx_Main_NativeErrataPayload
-- name    : DynApproxIdx_Main_NativeErrataPayload
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:24.217774+00:00
-- url     : https://prove2.me/theorems/8058f3bd-1f1c-5076-a585-cfb72e7b3ca1
-- title:
--   Materialize the slice vector for an errata payload
-- statement:
--   The physical program derives window tasks from actual catalog descriptors and appends the requested output vector. The edit modes realize the pure divergence copies exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_83.Def_DynApproxIdx_Main_NativeCatalogSliceTask
import Definitions.hex_62.hex_4a.Def_DynApproxIdx_Main_NativeErrataSliceCopies

namespace DynApproxIdx.Main.NativeErrataPayload
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativeCatalogSliceTask (Cut)
open NativeCatalogSliceBatch (Task capacity taskData result Live)
open NativeCatalogSliceWindow (data)
open NativeNumericFormation (wordsAt)

structure Piece where
  reference : Bool
  lo : Cut
  hi : Cut

def Piece.reg (p : Piece) := if p.reference then 32 else 33
def Piece.key (p : Piece) (ref key : Key) := if p.reference then ref else key
def Piece.task (p : Piece) (back : Bool) (ref key : Key) (depth : ℕ) :=
  NativeCatalogSliceTask.task back (p.key ref key) depth p.lo p.hi

def tasks (back : Bool) (ref key : Key) (depth : ℕ) (ps : List Piece) :=
  ps.map fun p=>p.task back ref key depth

inductive Form where
  | insertion
  | deletion
  | substitution
  | suffix
  | tail

def pieces : Form → List Piece
  | .insertion => [⟨false,.zero,.depth⟩,⟨true,.depth,.succ⟩,⟨false,.depth,.total⟩]
  | .deletion => [⟨false,.zero,.depth⟩,⟨false,.succ,.total⟩]
  | .substitution => [⟨false,.zero,.depth⟩,⟨true,.depth,.succ⟩,⟨false,.succ,.total⟩]
  | .suffix => [⟨false,.depth,.total⟩]
  | .tail => [⟨false,.succ,.total⟩]

def forms (depth refLength keyLength : ℕ) : List Form :=
  if depth < refLength then
    if depth < keyLength then [.insertion,.deletion,.substitution] else [.insertion]
  else []

def material (back : Bool) (ref key : Key) (depth : ℕ) (f : Form) :=
  result back (tasks back ref key depth (pieces f))

def Semantic : Prop :=
  ∀ (back : Bool) (ref key : Key),NativeErrataSliceCopies.valid back ref.slices → NativeErrataSliceCopies.valid back key.slices →
    let d:=ErrataDivergence.lcp (ref.text back) (key.text back)
    let out:=(forms d (ref.text back).length (key.text back).length).map (material back ref key d)
    out.map (NativeCatalogSliceWindow.spell back)=ErrataDivergence.copies (ref.text back) (key.text back) ∧
    (∀ row∈out,NativeErrataSliceCopies.valid back row) ∧
    (out.map List.length).sum ≤ 6*key.slices.length+2*ref.slices.length

def emit : ℕ → List Piece → Cmd
  | _,[] => .skip
  | i,p::ps => .seq (NativeCatalogSliceTask.program i p.reg p.lo p.hi) (emit (i+1) ps)

def program (back : Bool) (ps : List Piece) :=
  Cmd.seq (emit 0 ps) (.seq (.set 9 (Expr.lit ps.length)) (NativeCatalogSliceBatch.program back))

structure Input (back : Bool) (R table dst depth : ℕ) (ref key : Key) (ps : List Piece) (s : NatState) : Prop where
  tableLo : 128 ≤ table
  tableHi : table+4*ps.length < R
  dstLo : 128 ≤ dst
  dstHi : dst+6*capacity (tasks back ref key depth ps) < R
  tableApart : table+4*ps.length ≤ dst ∨ dst+6*capacity (tasks back ref key depth ps) ≤ table
  tableReg : s.mem 8=table
  dstReg : s.mem 10=dst
  readKey : ∀p∈ps,∀j<ps.length,NativeCatalogSliceTask.Input back R table j p.reg depth (p.key ref key) s
  sources : ∀ t∈tasks back ref key depth ps,Live back R dst (capacity (tasks back ref key depth ps)) s t ∧
    (table+4*ps.length ≤ t.src ∨ t.src+6*t.slices.length ≤ table)

def Spec : Prop :=
  (∀ (back : Bool) (R table dst depth : ℕ) (ref key : Key) (ps : List Piece) (s : NatState),
    Input back R table dst depth ref key ps s →
    let ts:=tasks back ref key depth ps
    let out:=result back ts
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*capacity ts+16*ps.length+4 ∧ BEval R (program back ps) s cost d ∧
      wordsAt d.mem dst (data out) ∧ d.mem 12=out.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠9 → j∉NativeCatalogSliceBatch.scratch →
        (j < table ∨ table+4*ps.length ≤ j) → (j < dst ∨ dst+6*capacity ts ≤ j) → d.mem j=s.mem j) ∧
  ∀back ps,(program back ps).room
end DynApproxIdx.Main.NativeErrataPayload


