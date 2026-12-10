-- Prove2me | Definitions.hex_54.hex_1a.Def_DynApproxIdx_Main_NativeFringeArmPointer
-- name    : DynApproxIdx_Main_NativeFringeArmPointer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:54:58.660978+00:00
-- url     : https://prove2.me/theorems/541ab7a6-9b81-5c5b-a4e5-bb1ba8ea1d5f
-- title:
--   Move between adjacent serialized fringe jobs
-- statement:
--   The compiled cursor routine advances or retreats by the eight words of one job record. It preserves all addressable registers and memory except the cursor, never consumes a coin, and retains the input and output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential preparation of two substring fringes.

import Definitions.hex_e8.hex_ca.Def_DynApproxIdx_Main_NativeFringePhaseTransport

namespace DynApproxIdx.Main.NativeFringeArmPointer
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def move (back : Bool) := Cmd.set 62 (if back then reg 62-8 else reg 62+8)
def src (back : Bool) (start : ℕ) := if back then start+8 else start
def dst (back : Bool) (start : ℕ) := if back then start else start+8

def Spec := ∀ (σ w start pc : ℕ) (back : Bool) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  start+8 < cap σ → 8*((move back).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  (c.mem 62).toNat=src back start → At P pc ((move back).emit.code pc) → c.pc=pc →
  ∃ k,k ≤ (move back).emit.size+2 ∧ let d:=run P ω c k
    d.pc=pc+(move back).emit.size ∧ (d.mem 62).toNat=dst back start ∧
    (∀i,Outside 64 i → i≠62 → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,(run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j
end DynApproxIdx.Main.NativeFringeArmPointer


