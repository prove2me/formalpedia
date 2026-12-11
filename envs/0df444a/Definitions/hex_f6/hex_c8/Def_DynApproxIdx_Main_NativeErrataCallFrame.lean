-- Prove2me | Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
-- name    : DynApproxIdx_Main_NativeErrataCallFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:16.365166+00:00
-- url     : https://prove2.me/theorems/f6c8d1c2-664e-58bc-af78-4b7bee88d685
-- title:
--   Save and restore call registers in a bounded native frame
-- statement:
--   The physical frame preserves catalog traversal arguments across the nested payload constructors. It costs exactly one native step per saved or restored register.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_78.hex_11.Def_DynApproxIdx_Main_NativeErrataPivotBucket

namespace DynApproxIdx.Main.NativeErrataCallFrame
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def address (offset : ℕ) := reg 63+Expr.lit offset

def save : ℕ → List ℕ → Cmd
  | _,[] => .skip
  | k,r::rs => .seq (.store (address k) (reg r)) (save (k+1) rs)

def restore : ℕ → List ℕ → Cmd
  | _,[] => .skip
  | k,r::rs => .seq (.set r (.load (address k))) (restore (k+1) rs)

def Spec : Prop :=
  (∀ (R base offset : ℕ) (regs : List ℕ) (s : NatState),
    ∀ (low : 128 ≤ base) (fit : base+offset+regs.length < R),
    s.mem 63=base → (∀ r∈regs,r < 63 ∧ s.mem r < R) →
    ∃ d,BEval R (save offset regs) s regs.length d ∧
      wordsAt d.mem (base+offset) (regs.map s.mem) ∧ d.mem 63=base ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j < base+offset ∨ base+offset+regs.length ≤ j → d.mem j=s.mem j) ∧
  (∀ (R base offset : ℕ) (regs vals : List ℕ) (s : NatState),
    128 ≤ base → base+offset+regs.length < R → s.mem 63=base → vals.length=regs.length →
    regs.Nodup → (∀ r∈regs,r < 63) → (∀ v∈vals,v < R) → wordsAt s.mem (base+offset) vals →
    ∃ d,BEval R (restore offset regs) s regs.length d ∧
      (∀ (i r v : ℕ),regs[i]?=some r → vals[i]?=some v → d.mem r=v) ∧ d.mem 63=base ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j∉regs → d.mem j=s.mem j) ∧
  ∀ offset regs,(∀r∈regs,r < 63) → (save offset regs).room ∧ (restore offset regs).room
end DynApproxIdx.Main.NativeErrataCallFrame


