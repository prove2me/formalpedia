-- Prove2me | Definitions.hex_67.hex_ee.Def_DynApproxIdx_Main_NativeFringeDirectory
-- name    : DynApproxIdx_Main_NativeFringeDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:05.456075+00:00
-- url     : https://prove2.me/theorems/67ee33d3-8a0c-5098-a658-43960cba6331
-- title:
--   Eight-word persistent substring directory entries
-- statement:
--   A directory entry supplies mode, companion plane, temporary record, frontier root, row length, partition plane, and compression workspace. The word RAM prepares the next layer in seventeen instructions, reading both fringe buffers and the interior endpoints through the shared header and retaining the inherited dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Pass-directory access for indexed substring recompression.

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths

namespace DynApproxIdx.Main.NativeFringeDirectory
open RangeTree.RAM SignatureArena NativeOrderedLookup NativeFragmentSplit NativeNumericFormation
open RangeTree.RAM.Expr (reg)

structure Row where
  mode : Pass
  companion : ℕ
  scratch : ℕ
  root : ℕ
  count : ℕ
  side : ℕ
  dst : ℕ
  limit : ℕ

def tag : Pass → ℕ
  | .runs => 0
  | .pairs => 1

def Row.words (r : Row) :=
  [tag r.mode,r.companion,r.scratch,r.root,r.count,r.side,r.dst,r.limit]

def coordinate (off : ℕ) := Expr.load (cell 63 12+Expr.lit off)

def loads : List (ℕ×Expr) :=
  [(16,cell 63 9),(17,cell 63 10),(18,cell 63 7),(19,cell 63 8),(20,cell 63 12),
   (45,coordinate 1),(50,coordinate 2),(36,cell 23 1),(37,cell 23 2),(44,cell 23 3),(46,cell 23 4),
   (24,cell 23 5),(25,cell 23 6),(26,cell 23 7)]

def setHeader :=
  Cmd.seq (.store (pointer 63 1) (reg 24)) (.seq (.store (pointer 63 5) (reg 25)) (.store (pointer 63 6) (reg 26)))

def prepare := Cmd.seq (assigns loads) setHeader
def changed : Finset ℕ := (loads.map Prod.fst).toFinset

/-- Only the next pass's side plane and scratch bounds are changed in the
header. The dictionary and both current fringe buffers carry through. -/
def Prepared (s : NatState) (p header endOfRows out : ℕ) (r : Row) (l nl q nr first stop : ℕ) :=
  s.mem 23=p ∧ s.mem 63=header ∧ s.mem (header+11)=endOfRows ∧ s.mem (header+12)=out ∧
  s.mem 16=l ∧ s.mem 17=nl ∧ s.mem 18=q ∧ s.mem 19=nr ∧ s.mem 20=out ∧ s.mem 45=first ∧ s.mem 50=stop ∧
  s.mem 36=r.companion ∧ s.mem 37=r.scratch ∧ s.mem 44=r.root ∧ s.mem 46=r.count ∧
  s.mem (header+1)=r.side ∧ s.mem (header+5)=r.dst ∧ s.mem (header+6)=r.limit

def Spec := (∀ (R p header endOfRows out : ℕ) (r : Row) (l nl q nr first stop : ℕ) (s : NatState),
    128 ≤ p → p+8<R → 128 ≤ header → header+13<R → 128 ≤ out → out+3<R →
    s.mem 23=p → s.mem 63=header → s.mem (header+11)=endOfRows → s.mem (header+12)=out →
    s.mem (header+9)=l → s.mem (header+10)=nl → s.mem (header+7)=q → s.mem (header+8)=nr →
    s.mem (out+1)=first → s.mem (out+2)=stop → wordsAt s.mem p r.words →
    (∀n∈r.words,n<R) → l<R → nl<R → q<R → nr<R → first<R → stop<R →
    ∃ d : NatState, BEval R prepare s 17 d ∧ Prepared d p header endOfRows out r l nl q nr first stop ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉changed → i≠header+1 → i≠header+5 → i≠header+6 → d.mem i=s.mem i) ∧ prepare.room

end DynApproxIdx.Main.NativeFringeDirectory


