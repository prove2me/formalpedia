-- Prove2me | Definitions.hex_e6.hex_a9.Def_DynApproxIdx_Main_NativeRawApproximateStart
-- name    : DynApproxIdx_Main_NativeRawApproximateStart
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:35:27.393303+00:00
-- url     : https://prove2.me/theorems/e6a9ca80-83b2-514d-973e-d7902d92feee
-- title:
--   Decide a candidate start using raw letters and bounded restart storage
-- statement:
--   The RAM checks all candidate edit scripts using the same restart fields and agrees with the exact approximate-match recurrence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f0.hex_43.Def_DynApproxIdx_Main_NativeRawApproximatePath
import Definitions.hex_5c.hex_c1.Def_DynApproxIdx_Main_NativeApproximateStart
import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main.NativeRawApproximateStart
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeApproximateStart (save power reset restore record get)
open NativeApproximatePath (reads paths Job)

def step := Cmd.seq restore (.seq NativeRawApproximatePath.program record)
def loop := Cmd.whileLt (get 25) (get 26) step
def program := Cmd.seq save (.seq power (.seq reset (.seq loop (.set 6 (get 27)))))
def work (m k : ℕ) (edit : Bool) := (NativeRawApproximatePath.work m k+10)*paths edit k+3*k+16

structure Ready (R tmp a b : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState)
    extends NativeRawApproximatePath.Anchor R tmp a b xs ys edit s where
  temp : s.mem 37 = tmp

def Natural : Prop :=
  (∀ (R tmp a b p q m n k z : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState),
    128 ≤ tmp → tmp+28 < R → k < R → paths edit k < R → p+m ≤ xs.length → q+n ≤ ys.length →
    Ready R tmp a b xs ys edit s → Job s p q m n k z →
    ∃ (i : ℕ) (d : NatState), i ≤ work m k edit ∧ BEval R program s i d ∧
      d.mem 6=(if 0<(ShortWindow.visit edit (fun p q=>(reads xs ys p q,0)) k p q m n).score then 1 else 0) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,j ∉ NativeRawApproximatePath.scratch → (j < tmp+10 ∨ tmp+28 ≤ j) → d.mem j=s.mem j) ∧ Ready R tmp a b xs ys edit d) ∧ program.room

def Physical : Prop :=
  ∀ (σ bits tmp a b p q m n k z : ℕ) (xs ys : List ℕ) (edit : Bool) (s : NatState),
    128 ≤ tmp → tmp+28 < cap σ → k < cap σ → paths edit k < cap σ → p+m ≤ xs.length → q+n ≤ ys.length →
    Ready (cap σ) tmp a b xs ys edit s → Job s p q m n k z → (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ bits →
    ∀ (P : DynBrooks.Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : DynBrooks.Config bits),
      c.pc=pc → At P pc (program.emit.code pc) → Matches s (view c) →
      ∃ t,t ≤ (program.emit.size+2)*work m k edit ∧ let d:=DynBrooks.run P η c t
        d.pc=pc+program.emit.size ∧
        (d.mem 6).toNat=(if 0<(ShortWindow.visit edit (fun p q=>(reads xs ys p q,0)) k p q m n).score then 1 else 0) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j,Outside 64 j → j ∉ NativeRawApproximatePath.scratch → (j < tmp+10 ∨ tmp+28 ≤ j) → d.mem j=c.mem j) ∧
        (∀j<t,¬DynBrooks.IsCompleted P (DynBrooks.run P η c j)) ∧
        ∀j≤t,(DynBrooks.run P η c j).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P η c j)≤usedCells c+j

def ScriptFit : Prop :=
  ∀ k s σ scale edit, RestrictedSeq k s σ → s ≤ scale → paths edit k < cap scale

end DynApproxIdx.Main.NativeRawApproximateStart


