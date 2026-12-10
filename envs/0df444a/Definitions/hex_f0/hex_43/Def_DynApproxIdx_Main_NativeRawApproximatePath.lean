-- Prove2me | Definitions.hex_f0.hex_43.Def_DynApproxIdx_Main_NativeRawApproximatePath
-- name    : DynApproxIdx_Main_NativeRawApproximatePath
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:33:53.835613+00:00
-- url     : https://prove2.me/theorems/f043f2ed-a68b-5f66-85c3-195b546f76da
-- title:
--   Execute one approximate match script over raw arrays
-- statement:
--   The RAM evaluates a prescribed Hamming or edit script using bounded direct prefix lookup and the checked mismatch transitions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_e1.Def_DynApproxIdx_Main_NativeRawPrefix
import Definitions.hex_1d.hex_32.Def_DynApproxIdx_Main_NativeApproximatePath

namespace DynApproxIdx.Main.NativeRawApproximatePath
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open RangeTree.RAM.Expr (reg)
open NativeApproximatePath (stage handle reads path Job)

def step := Cmd.seq stage (.seq NativeRawPrefix.program handle)
def loop := Cmd.whileLt 1 (reg 6) step
def program := Cmd.seq (.set 6 2) loop
def work (m k : ℕ) := (4*m+21)*(k+1)+2
def scratch := ([6,19,20,21,22,25,60,61,62,63] : List ℕ).toFinset

structure Anchor (R tmp a b : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState) : Prop where
  first : s.mem 16 = a
  second : s.mem 17 = b
  canEdit : s.mem 31 = (if edit then 1 else 0)
  firstLow : 128 ≤ a
  secondLow : 128 ≤ b
  firstHigh : a+xs.length ≤ tmp
  secondHigh : b+ys.length ≤ tmp
  lettersA : ∀x ∈ xs, x < R
  lettersB : ∀y ∈ ys, y < R
  wordsA : wordsAt s.mem a xs
  wordsB : wordsAt s.mem b ys

def Natural : Prop :=
  (∀ (R tmp a b p q m n k z : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState),
    128 ≤ tmp → tmp < R → k < R → z < R → p+m ≤ xs.length → q+n ≤ ys.length →
    Anchor R tmp a b xs ys edit s → Job s p q m n k z →
    ∃ (i : ℕ) (d : NatState), i ≤ work m k ∧ BEval R program s i d ∧
      d.mem 6=(if path edit (reads xs ys) k p q m n z then 1 else 0) ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,j ∉ scratch → (j < tmp+10 ∨ tmp+19 ≤ j) → d.mem j=s.mem j) ∧ Anchor R tmp a b xs ys edit d) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits tmp a b p q m n k z : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState),
    128 ≤ tmp → tmp < cap σ → k < cap σ → z < cap σ → p+m ≤ xs.length → q+n ≤ ys.length →
    Anchor (cap σ) tmp a b xs ys edit s → Job s p q m n k z → (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (P : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
      ∃ t,t ≤ (program.emit.size+2)*work m k ∧ let d:=DynBrooks.run P η c t
        d.pc=pc+program.emit.size ∧ (d.mem 6).toNat=(if path edit (reads xs ys) k p q m n z then 1 else 0) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j,Outside 64 j → j ∉ scratch → (j < tmp+10 ∨ tmp+19 ≤ j) → d.mem j=c.mem j) ∧
        (∀j<t,¬DynBrooks.IsCompleted P (DynBrooks.run P η c j)) ∧
        ∀j≤t,(DynBrooks.run P η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeRawApproximatePath


