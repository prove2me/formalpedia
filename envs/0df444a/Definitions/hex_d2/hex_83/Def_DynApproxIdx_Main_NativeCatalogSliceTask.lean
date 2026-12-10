-- Prove2me | Definitions.hex_d2.hex_83.Def_DynApproxIdx_Main_NativeCatalogSliceTask
-- name    : DynApproxIdx_Main_NativeCatalogSliceTask
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:31.673493+00:00
-- url     : https://prove2.me/theorems/d283371e-4690-52f5-80db-d5156c3cd071
-- title:
--   Create a compact window task from its stored catalog key
-- statement:
--   The RAM reads the actual source-vector pointer, piece count, and any required total length before writing a batch record.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5f.hex_06.Def_DynApproxIdx_Main_NativeCatalogSliceBatch
import Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder

namespace DynApproxIdx.Main.NativeCatalogSliceTask
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativeCatalogSliceBatch (Task fields)
open NativeNumericFormation (wordsAt)

inductive Cut where
  | zero
  | depth
  | succ
  | total

def Cut.index : Cut → ℕ → ℕ → ℕ
  | .zero,_,_ => 0
  | .depth,d,_ => d
  | .succ,d,_ => d+1
  | .total,_,n => n

def member (r k : ℕ) := Expr.load (reg r+Expr.lit k)
def Cut.expr (r : ℕ) : Cut → Expr
  | .zero => 0
  | .depth => reg 34
  | .succ => reg 34+1
  | .total => member r 2

def task (back : Bool) (x : Key) (d : ℕ) (lo hi : Cut) : Task :=
  ⟨x.vector,x.slices,lo.index d (x.text back).length,hi.index d (x.text back).length⟩

def addr (slot k : ℕ) := reg 8+Expr.lit (4*slot+k)
def program (slot r : ℕ) (lo hi : Cut) :=
  cmds [.store (addr slot 0) (member r 0),.store (addr slot 1) (member r 1),
    .store (addr slot 2) (lo.expr r),.store (addr slot 3) (hi.expr r)]

structure Input (back : Bool) (R table slot r depth : ℕ) (x : Key) (s : NatState) : Prop where
  tableLo : 128 ≤ table
  tableHi : table+4*slot+4 < R
  descriptorLo : 128 ≤ x.descriptor
  descriptorHi : x.descriptor+3 < R
  apart : x.descriptor+3 ≤ table+4*slot ∨ table+4*slot+4 ≤ x.descriptor
  regFit : r < 64
  endFit : depth+1 < R
  regs : s.mem 8=table ∧ s.mem r=x.descriptor ∧ s.mem 34=depth
  stored : wordsAt s.mem x.descriptor (x.words back)
  values : ∀j∈x.words back,j < R

def Frame (p : ℕ) (s d : NatState) : Prop :=
  ∀ j,j < p ∨ p+4 ≤ j → d.mem j=s.mem j

def Physical : Prop :=
  (∀ (back : Bool) (R table slot r depth : ℕ) (x : Key) (lo hi : Cut) (s : NatState),
    Input back R table slot r depth x s →
    ∃ d,BEval R (program slot r lo hi) s 4 d ∧ wordsAt d.mem (table+4*slot) (fields (task back x depth lo hi)) ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame (table+4*slot) s d) ∧
    ∀ slot r lo hi,(program slot r lo hi).room
end DynApproxIdx.Main.NativeCatalogSliceTask


