-- Prove2me | Definitions.hex_c8.hex_13.Def_DynApproxIdx_Main_NativeStringRecordFill
-- name    : DynApproxIdx_Main_NativeStringRecordFill
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T09:28:39.150573+00:00
-- url     : https://prove2.me/theorems/c8138c10-8075-56fe-aa56-831d69c2001a
-- title:
--   Strided initialization of native string records
-- statement:
--   A loop issues a fixed register template at consecutive records. The extra record is used for the invalid-handle descriptor in a string table.
-- source:
--   Derived RAM initialization lemma for the native string service in Dynamic Approximate Text Indexing.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
namespace DynApproxIdx.Main.StringDrivers.Boot
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
/-- Write the first j fields of a fixed stride, at record number reg 9.
Only registers 0 through 8 are used as sources. -/
def write (b off stride : ℕ) (f : ℕ → ℕ) : ℕ → Cmd
 | 0 => .skip
 | j+1 => .seq (write b off stride f j)
    (.store (reg b + .lit off + .lit stride * reg 9 + .lit j) (reg (f j)))

def loop (b off stride : ℕ) (f : ℕ → ℕ) : Cmd :=
  .whileLt 0 (reg 9) (.seq (.set 9 (reg 9 - 1)) (write b off stride f stride))

def fill (b off stride : ℕ) (f : ℕ → ℕ) (r : ℕ) : Cmd :=
  .seq (.set 9 (reg r + 1)) (loop b off stride f)

structure Written (s t : NatState) (d stride n : ℕ) (f : ℕ → ℕ) : Prop where
  input : t.input = s.input
  output : t.output = s.output
  atCell : ∀ k < n, ∀ j < stride, t.mem (d + stride*k + j) = s.mem (f j)
  same : ∀ i, i ≠ 9 → (i < d ∨ d + stride*n ≤ i) → t.mem i = s.mem i

def charge (stride n : ℕ) := 1 + ((stride+2)*(n+1)+1)

/-- Fill n+1 records so a table of n valid handles also has its final sentinel. -/
def RecordFill : Prop :=
  ∀ (b off stride : ℕ) (f : ℕ → ℕ) (r : ℕ),
  (fill b off stride f r).room ∧
  ∀ (R n d : ℕ) (s : NatState), b < 9 → r < 9 → 128 ≤ d → off < R → stride < R →
    (∀ a < stride, f a < 9) → 1 < R → s.mem b + off = d → (∀ i < 9, s.mem i < R) →
    s.mem r = n → n+1 < R →
    ∃ t, BEval R (fill b off stride f r) s (charge stride n) t ∧ Written s t d stride (n+1) f

end DynApproxIdx.Main.StringDrivers.Boot


