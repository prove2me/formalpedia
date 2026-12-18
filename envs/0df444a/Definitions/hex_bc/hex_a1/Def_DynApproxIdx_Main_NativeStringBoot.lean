-- Prove2me | Definitions.hex_bc.hex_a1.Def_DynApproxIdx_Main_NativeStringBoot
-- name    : DynApproxIdx_Main_NativeStringBoot
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T09:29:27.433018+00:00
-- url     : https://prove2.me/theorems/bca14f31-d5d0-5a4a-9009-6ee7b19b4ccd
-- title:
--   Shared empty parse column and native string table
-- statement:
--   Specify the native pool of handles and the fixed bootstrap command for empty strings. Each handle and the invalid-handle sentinel may share the same measured pass directory and terminal cell.
-- source:
--   Native initialization for persistent string calls in Dynamic Approximate Text Indexing.

import Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual
import Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex
import Definitions.hex_c8.hex_13.Def_DynApproxIdx_Main_NativeStringRecordFill

namespace DynApproxIdx.Main.StringDrivers
open NativeLiteralSliceEqual NativeFragmentEndpoint
open NativeContextRead (base)
open SignatureArena (Bin)
open StaticErrataOracleIndex (Corpus wordAt)
def slot (p h : ℕ) := p+4+4*h

/-- All tree links and their numeric summaries lie beyond the mutable descriptors.
The upper bound comes from the existing treeAt invariant. -/
def Placed (F C : ℕ) (m : ℕ → ℕ) (p : ℕ) (u : Bin) : Prop :=
  F ≤ p ∧ F ≤ base C p ∧ match u with
    | .tip .. => True
    | .fork _ a b => Placed F C m (m (p+5)) a ∧ Placed F C m (m (p+6)) b

def Rooted (F : ℕ) (m : ℕ → ℕ) (a : Side) : Prop :=
  ∀ u, a.tree = some u → Placed F a.row.companion m a.row.source u

inductive Shelf (F R H q tag : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (m : ℕ → ℕ) : ℕ → List ParseSymbol → List FragmentPass → Prop
  | last {d xs} (lo : F ≤ tag) (term : Terminal R q tag name inv xs m) :
      Shelf F R H q tag name inv m d xs []
  | step {d xs op ops a} (lo : F ≤ d) (place : Rooted F m a)
      (row : RowSource R q d name inv op xs a m) (low : depth a.tree ≤ H)
      (tail : Shelf F R H q tag name inv m (d+5) (op.apply xs) ops) :
      Shelf F R H q tag name inv m d xs (op::ops)

structure Descriptor where
  raw : ℕ
  rows : ℕ
  top : ℕ

def installed (m : ℕ → ℕ) (d n : ℕ) (e : Descriptor) :=
  m d = n ∧ m (d+1) = e.raw ∧ m (d+2) = e.rows ∧ m (d+3) = e.top

/-- Immutable backing store of a descriptor. Separation is inductive over
every node and every round. -/
structure Payload (F R H q B : ℕ) (ops : List FragmentPass) (name : ParseSymbol → ℕ)
    (inv : ℕ → ParseSymbol) (m : ℕ → ℕ) (e : Descriptor) (a : List ℕ) : Prop where
  size : a.length ≤ B
  start : F ≤ e.raw
  stop : e.raw + a.length < q
  data : ∀ i ≤ a.length, m (e.raw+i) = a[i]?.getD 0
  root : e.rows < q
  top : e.top < q
  column : Shelf F R H q e.top name inv m e.rows (a.map ParseSymbol.letter) ops

/-- The table occupies the half-open interval from p to F. The last slot is
the empty descriptor. No restriction prevents sharing an immutable subtree. -/
structure Pool (F R H q B p : ℕ) (ops : List FragmentPass) (name : ParseSymbol → ℕ)
    (inv : ℕ → ParseSymbol) (m : ℕ → ℕ) (C : Corpus) : Prop where
  low : 128 ≤ p
  gap : slot p C.size + 4 ≤ F
  high : F ≤ q
  fits : q+19 < R
  depth : ops.length < R
  bound : B < R
  size : C.size ≤ B
  n : m p = C.size
  passes : m (p+1) = ops.length
  temp : m (p+2) = q
  limit : m (p+3) = B
  entry : ∀ h ≤ C.size, ∃ e, installed m (slot p h) (wordAt C h).length e ∧
    Payload F R H q B ops name inv m e (wordAt C h)


end DynApproxIdx.Main.StringDrivers

namespace DynApproxIdx.Main.StringDrivers.Boot
open RangeTree.RAM NativeLiteralSliceEqual
open StaticErrataOracleIndex (Corpus wordAt)
def schedule : List (Finset ParseSymbol) → List FragmentPass
 | [] => []
 | a::as => .runs :: .half a :: schedule as

def emptyCorpus (n : ℕ) : Corpus := Array.replicate n []

def headField (i : ℕ) := i+1
def descField (i : ℕ) := if i=0 then 7 else 5
def rowField (i : ℕ) := if i=7 then 8 else 7

/-- A fixed program independent of corpus capacity and number of parse rounds.
Row zero aliases a zero-valued sentinel byte and the terminal tag. We initialize one
extra pair so these aliases remain valid when the pass list is empty. -/
def boot : Cmd := .seq (fill 0 0 4 headField 7)
  (.seq (fill 0 4 4 descField 1) (fill 5 0 10 rowField 6))

def cost (n D : ℕ) := charge 4 0 + (charge 4 n + charge 10 D)

structure Space (R F q B p n D : ℕ) : Prop where
  low : 128 ≤ p
  slots : slot p n + 4 ≤ F
  rows : F+10*(D+1) ≤ q
  fits : q+19 < R
  capacity : n ≤ B
  bound : B < R

/-- Register interface. These are scalar lengths and addresses, no heap inputs. -/
structure Args (F q B p n D : ℕ) (s : NatState) : Prop where
  base : s.mem 0 = p
  count : s.mem 1 = n
  passes : s.mem 2 = 2*D
  tmp : s.mem 3 = q
  bound : s.mem 4 = B
  rows : s.mem 5 = F
  rounds : s.mem 6 = D
  zero : s.mem 7 = 0
  one : s.mem 8 = 1


def BootSpec : Prop :=
  boot.room ∧ (∀ n D, cost n D = 6*n + 12*D + 30) ∧
  ∀ (R F H q B p n : ℕ) (s : NatState) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (masks : List (Finset ParseSymbol)), Space R F q B p n masks.length →
    Args F q B p n masks.length s →
    ∃ t, BEval R boot s (cost n masks.length) t ∧
      Pool F R H q B p (schedule masks) name inv t.mem (emptyCorpus n) ∧
      t.input=s.input ∧ t.output=s.output ∧
      ∀ j, 128 ≤ j → (j < p ∨ q ≤ j) → t.mem j=s.mem j

end DynApproxIdx.Main.StringDrivers.Boot


