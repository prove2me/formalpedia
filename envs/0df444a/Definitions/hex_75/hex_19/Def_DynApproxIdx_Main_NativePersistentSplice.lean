-- Prove2me | Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice
-- name    : DynApproxIdx_Main_NativePersistentSplice
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:41:13.487917+00:00
-- url     : https://prove2.me/theorems/7519f07d-0b58-5b9d-bf93-a20bf1149afc
-- title:
--   Persistent native sequence replacement by exact split and join
-- statement:
--   Let a balanced persistent sequence and replacement have combined population $m$, and put $L=1+\lfloor\log_2(m+1)\rfloor$. For arbitrary representable insertion rank and deletion count, a fixed register program returns precisely the measured-sequence splice. It preserves all old arena records and uses at most $1700L^2$ bounded native steps and $1100L^2$ fresh words. Empty operands, deletions past the end, and insertion into the empty tree are included.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path editing for ordered signature dictionaries and sequence maintenance.

import Definitions.hex_af.hex_0d.Def_DynApproxIdx_Main_NativeRankSplit

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

def divideTicks (n : ℕ) : Table → ℕ | none => 3 | some t => 14*t.height+187*splitCost orderOps t n+9
def divideWords (n : ℕ) : Table → ℕ | none => 0 | some t => 3*t.height+123*splitCost orderOps t n

def nativeDivide (root ordinal : ℕ) : Cmd := .ifLt 0 (reg root)
  (.seq (.set 38 (reg root)) (.seq (.set 35 (reg ordinal)) nativeSplit)) (.seq (.set 40 0) (.set 41 0))

def nativeSplice : Cmd := .seq (nativeDivide 50 52) (.seq (.set 54 (reg 40)) (.seq (nativeDivide 41 53)
  (.seq (catCall 54 51 55) (catCall 55 41 54))))

def spliceWords (x repl : Table) (i n : ℕ) :=
  let first:=divide orderOps x i
  let right:=(divide orderOps first.2 n).2
  divideWords i x+divideWords n first.2+41*joinCost first.1 repl+41*joinCost (cat orderOps first.1 repl) right

def spliceTicks (x repl : Table) (i n : ℕ) :=
  let first:=divide orderOps x i
  let right:=(divide orderOps first.2 n).2
  divideTicks i x+1+divideTicks n first.2+60*joinCost first.1 repl+60*joinCost (cat orderOps first.1 repl) right

def spliceRegisters := insert 54 (insert 55 splitRegisters)

/-- Root 50 holds the existing sequence, root 51 its replacement, and registers
52 and 53 hold the initial rank and deletion count. Root 54 is the exact
persistent splice defined by two sequence divisions and two concatenations. -/
def NativePersistentSpliceSpec : Prop :=
  (∀ (R B top i n : ℕ) (x repl : Table) (s : NatState), B<R → 128 ≤ top → top+spliceWords x repl i n<R →
    optCount x+optCount repl<R → i<R → n<R → Sound orderOps x → Sound orderOps repl → s.mem 6=top → s.mem 52=i → s.mem 53=n →
    optionPlaced B R top s 50 x → optionPlaced B R top s 51 repl →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ spliceTicks x repl i n ∧ words ≤ spliceWords x repl i n ∧ BEval R nativeSplice s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 54 (splice orderOps x i n repl) ∧
      Sound orderOps (splice orderOps x i n repl) ∧ optCount (splice orderOps x i n repl)≤optCount x+optCount repl ∧
      ∀j,j∉spliceRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeSplice.room

end DynApproxIdx.Main.SignatureArena


