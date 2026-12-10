-- Prove2me | Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned
-- name    : DynApproxIdx_Main_NativeBranchBoundedUnsigned
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T15:16:32.679385+00:00
-- url     : https://prove2.me/theorems/8cffc527-5714-5ef5-89c0-8888693e95f7
-- title:
--   Bounded native comparison and branch on two existing words
-- statement:
--   Three fixed instructions select either of two labels using two existing words. All other words, the tape position, and I/O are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeBranchBoundedUnsigned
open DynBrooks RangeTree.RAM

def code (r a b yes no : ℕ) : Program := [.sub r a b,.bltz r yes,.jmp no]
def target (x y yes no : ℕ) := if x < y then yes else no
def ticks (x y : ℕ) := if x < y then 2 else 3

def Spec := ∀ (w pc r a b x y yes no : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  At P pc (code r a b yes no) → s.pc=pc → (s.mem a).toNat=x → (s.mem b).toNat=y →
  2*x < 2^w → 2*y < 2^w →
  let d:=run P ω s (ticks x y)
  d.pc=target x y yes no ∧ (∀i,i≠r → d.mem i=s.mem i) ∧ d.input=s.input ∧ d.output=s.output ∧
  (∀i < ticks x y,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ ticks x y,
    (run P ω s i).coinPos=s.coinPos ∧ usedCells (run P ω s i) ≤ usedCells s+1
end DynApproxIdx.Main.NativeBranchBoundedUnsigned


