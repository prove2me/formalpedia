-- Prove2me | Definitions.hex_7b.hex_6e.Def_DynApproxIdx_Main_NativeBoundedRegisterBisect
-- name    : DynApproxIdx_Main_NativeBoundedRegisterBisect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:32:21.234799+00:00
-- url     : https://prove2.me/theorems/7b6e788a-19d5-5cc2-966d-4ff8c8f25e40
-- title:
--   Supply bounded live cursors to a native binary-search comparator
-- statement:
--   The binary search exposes its live cursor bound to the callback, allowing comparisons to save their values in RAM safely.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect

namespace DynApproxIdx.Main.NativeBoundedRegisterBisect
open RangeTree.RAM NativeTerminalBisect

/-- A comparison can save both search cursors when they are live bounded
values. The binary-search controller supplies that invariant at every call. -/
def BoundedComparator (R bound size : ℕ) (I : NatState→Prop) (hold : ℕ→Prop) (test : ℕ→Bool) (cmp : Cmd) : Prop :=
  ∀ s,I s → s.mem 62 < size → s.mem 60+s.mem 61 ≤ size →
    ∃ (n : ℕ) (t : NatState),BEval R cmp s n t ∧ n ≤ bound ∧ I t ∧
      t.mem 22=(if test (s.mem 62) then 1 else 0) ∧ (∀j,60 ≤ j → j ≤ 63 → t.mem j=s.mem j) ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,hold j → t.mem j=s.mem j

def Spec : Prop :=
  ∀ (R bound size lo width : ℕ) (I : NatState→Prop) (hold : ℕ→Prop) (test : ℕ→Bool) (cmp : Cmd) (s : NatState),
    Stable I → (∀j,hold j → untouchedRegister j) → BoundedComparator R bound size I hold test cmp → I s →
    2 < R → size < R → s.mem 60=lo → s.mem 61=width → lo+width ≤ size →
    let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (width+1)) lo width test
    ∃ (n : ℕ) (d : NatState),BEval R (seek cmp) s n d ∧ n ≤ 1+(bound+6)*ans.2.length ∧
      ans.2.length ≤ Nat.clog 2 (width+1) ∧ I d ∧ d.mem 60=ans.1 ∧ d.mem 61=0 ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,hold j → d.mem j=s.mem j
end DynApproxIdx.Main.NativeBoundedRegisterBisect


