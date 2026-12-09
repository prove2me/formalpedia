-- Prove2me | Definitions.hex_a0.hex_0a.Def_DynApproxIdx_Main_RangeTableArenas
-- name    : DynApproxIdx_Main_RangeTableArenas
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:12:59.130482+00:00
-- url     : https://prove2.me/theorems/a00a8c0e-de73-563c-8726-a8013c3c0f5e
-- title:
--   Heap-address translation for independently selected range-tree tables
-- statement:
--   A checked command trace on one local range tree runs at a relocatable program offset on the shared heap. Distinct table numbers have disjoint physical cells. The resulting bounded trace retains exactly the same number of source commands and effects on the selected table, together with a native tick bound, preservation of every other table, and the coin and memory estimates at intermediate ticks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the multiple point sets of a two-sided dictionary and independent dyadic blocks.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
namespace DynApproxIdx.Main.RangeTableArenas
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Any number of rectangle tables share one heap. Registers 58 and 59 hold
the selected table number and the base address of the table arena. -/
def cell (base bank a:ℕ) := base + 128 + Nat.pair bank a
def index (e:Expr) := (reg 59+128) + .bin .pair (reg 58) e

def addressForm : Expr → Bool
  | .bin .add (.lit n) _ => 128≤n
  | _ => false

def separated : Expr → Bool
  | .lit _ => true
  | .reg r => r<58
  | .bin _ a b => separated a && separated b
  | .load e => addressForm e && separated e

def permits : Cmd → Bool
  | .skip => true
  | .read r => r<58
  | .write e => separated e
  | .set r e => decide (r<58) && separated e
  | .store a e => addressForm a && separated a && separated e
  | .seq x y => permits x && permits y
  | .ifLt a b x y => separated a && separated b && permits x && permits y
  | .whileLt a b x => separated a && separated b && permits x

def embed : Expr → Expr
  | .lit n => .lit n
  | .reg r => .reg r
  | .bin op a b => .bin op (embed a) (embed b)
  | .load e => .load (index (embed e))

def embedCmd : Cmd → Cmd
  | .skip => .skip
  | .read r => .read r
  | .write e => .write (embed e)
  | .set r e => .set r (embed e)
  | .store a e => .store (index (embed a)) (embed e)
  | .seq x y => .seq (embedCmd x) (embedCmd y)
  | .ifLt a b x y => .ifLt (embed a) (embed b) (embedCmd x) (embedCmd y)
  | .whileLt a b x => .whileLt (embed a) (embed b) (embedCmd x)

/-- A local trace may start with arbitrary values in unused registers and
compiler temporaries. All of its external table entries have physical images. -/
structure Image (base bank:ℕ) (s t:NatState) : Prop where
  input : t.input=s.input
  output : t.output=s.output
  baseReg : t.mem 59=base
  bankReg : t.mem 58=bank
  reg : ∀r,r<58 → t.mem r=s.mem r
  heap : ∀a,128 ≤ a → t.mem (cell base bank a)=s.mem a

def Untouched (base bank i:ℕ) := 58 ≤ i ∧ ∀a,128 ≤ a → i≠cell base bank a
end DynApproxIdx.Main.RangeTableArenas


