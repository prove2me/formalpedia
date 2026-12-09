-- Prove2me | Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance
-- name    : DynApproxIdx_Main_NativeSpliceProvenance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:09:18.692666+00:00
-- url     : https://prove2.me/theorems/89ddcb6e-b533-5cbe-8350-171089d25b69
-- title:
--   Physical reachability of reused signature nodes after a native ordinal splice
-- statement:
--   The checked word-RAM splice returns its specified ordered tree within the original time and allocation bounds. Every physical output node below the starting allocation cursor was reachable from the original sequence or its replacement in the initial memory. The two operand trees may overlap. The property supports cache reuse for locally updated parse and anchor indexes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, persistent measured sequence splices used by the local dynamic index.

import Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice

namespace DynApproxIdx.Main.SignatureProvenance
open SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM

def roots (m : ℕ→ℕ) (p : ℕ) : Bin→Finset ℕ
  | .tip _ _ => {p}
  | .fork _ a b => insert p (roots m (m (p+5)) a ∪ roots m (m (p+6)) b)

def optional (s : NatState) (r : ℕ) : Table→Finset ℕ
  | none => ∅
  | some a => roots s.mem (s.mem r) (encode a)

/-- Old roots in the persistent output are physically reachable in one of
the original operands. The result also applies to overlapping source trees. -/
def NativeSpliceProvenanceSpec : Prop :=
  ∀ (R B top i n : ℕ) (x repl : Table) (s : NatState), B<R → 128 ≤ top → top+spliceWords x repl i n<R →
    optCount x+optCount repl<R → i<R → n<R → Sound orderOps x → Sound orderOps repl → s.mem 6=top → s.mem 52=i → s.mem 53=n →
    optionPlaced B R top s 50 x → optionPlaced B R top s 51 repl →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ spliceTicks x repl i n ∧ words ≤ spliceWords x repl i n ∧ BEval R nativeSplice s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 54 (splice orderOps x i n repl) ∧
      (∀j,j∈optional d 54 (splice orderOps x i n repl) → j<top → j∈optional s 50 x ∪ optional s 51 repl) ∧
      ∀j,j∉spliceRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j

end DynApproxIdx.Main.SignatureProvenance


