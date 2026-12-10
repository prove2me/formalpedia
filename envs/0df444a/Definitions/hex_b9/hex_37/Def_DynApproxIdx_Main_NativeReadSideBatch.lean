-- Prove2me | Definitions.hex_b9.hex_37.Def_DynApproxIdx_Main_NativeReadSideBatch
-- name    : DynApproxIdx_Main_NativeReadSideBatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:10:34.648259+00:00
-- url     : https://prove2.me/theorems/b937d7dc-df45-5ee8-a1ba-2c16fc16896b
-- title:
--   Three-instruction guard for a compact query-side packet scan
-- statement:
--   Three word-RAM instructions compare the cursor with the end of the input. If a packet remains they read its identifier. At the end they jump to the continuation. Only two designated registers change and no coins are consumed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact packet traversal for substring partition preparation.

import Definitions.hex_7c.hex_a8.Def_DynApproxIdx_Main_NativeMaterializedQuerySide

namespace DynApproxIdx.Main.NativeReadSideBatch
open DynBrooks RangeTree.RAM TemporarySideJournal NativeMaterializedQuerySide
open RangeTree.RAM.Expr (reg)

def advance := Cmd.set 57 (reg 57+3)
def oneAt (pc : ℕ) := pc+4
def afterLookup (pc : ℕ) := lookupEnd (oneAt pc)+save.emit.size
def afterAdvance (pc : ℕ) := afterLookup pc+advance.emit.size
def endAt (pc : ℕ) := afterAdvance pc+1

def guardCode (pc : ℕ) : Program :=
  [.sub 54 57 58,.bltz 54 (pc+3),.jmp (endAt pc),.load 55 57]

def code (pc : ℕ) : Program :=
  guardCode pc ++ NativeMaterializedQuerySide.code (oneAt pc) ++ advance.emit.code (afterLookup pc) ++ [.jmp pc]

def guardRegs : Finset ℕ := {54,55}

def PrefixResult {w : ℕ} (pc p end' : ℕ) (s u : Config w) :=
  u.pc=(if p < end' then oneAt pc else endAt pc) ∧
  (p < end' → u.mem 55=s.mem p) ∧
  (∀i,i∉guardRegs → u.mem i=s.mem i) ∧ u.input=s.input ∧ u.output=s.output ∧ u.coinPos=s.coinPos

def PrefixSpec := ∀ (w pc p limit : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  128 ≤ p → p≤limit → 2*limit < 2^w → At P pc (guardCode pc) → s.pc=pc → (s.mem 57).toNat=p → (s.mem 58).toNat=limit →
  let d:=run P ω s 3
  PrefixResult pc p limit s d ∧ (∀i<3,¬IsCompleted P (run P ω s i)) ∧ ∀i≤3,usedCells (run P ω s i) ≤ usedCells s+↑i
end DynApproxIdx.Main.NativeReadSideBatch


