-- Prove2me | Definitions.hex_bf.hex_50.Def_DynApproxIdx_Main_NativeQueryLetterDescriptors
-- name    : DynApproxIdx_Main_NativeQueryLetterDescriptors
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:49:02.106917+00:00
-- url     : https://prove2.me/theorems/bf508977-6fbb-51c2-b9e7-58bdc718e0bd
-- title:
--   Build the native letter descriptors for an actual raw pattern
-- statement:
--   The code preserves the input pattern array, emits one real six-word letter descriptor per pattern position, and widens the comparison radix to cover every letter. The descriptor cursor and end are ready for the native batch interner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1c.hex_a4.Def_DynApproxIdx_Main_NativeNumericBatch

namespace DynApproxIdx.Main.NativeQueryLetterDescriptors
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt records)
open SignatureArena (emitFields)
open NumericParsePass (Item)
open OrderedNameTable (Key)

def items (P : List ℕ) : List Item := P.map (fun x=>.make (.letter x))
def row (x : ℕ) : List ℕ := [0,x,0,1,1,0]
def finalRadix (B : ℕ) (P : List ℕ) := P.foldl (fun b x=>max b (x+1)) B

def readLetter := Cmd.set 46 (.load (reg 16+reg 61))
def raiseRadix := Cmd.ifLt (reg 46) (reg 1) .skip (.set 1 (reg 46+1))
def writeRow := emitFields 59 0 [0,reg 46,0,1,1,0]
def step := Cmd.seq readLetter (.seq raiseRadix (.seq writeRow (.seq (.set 59 (reg 59+6)) (.set 61 (reg 61+1)))))
def loop := Cmd.whileLt (reg 61) (reg 0) step
def start := Cmd.seq (.set 59 (reg 17)) (.set 61 0)
def finish := Cmd.seq (.set 60 (reg 59)) (.set 59 (reg 17))
def program := Cmd.seq start (.seq loop finish)
def scratch : List ℕ := [1,46,59,60,61]

structure Input (R a q B : ℕ) (P : List ℕ) (s : NatState) : Prop where
  region : 128 ≤ a ∧ a+P.length ≤ q ∧ q+6*P.length < R
  slots : s.mem 0=P.length ∧ s.mem 16=a ∧ s.mem 17=q ∧ s.mem 1=B
  radix : B < R ∧ ∀x∈P,x+1 < R
  pattern : wordsAt s.mem a P

def Spec : Prop :=
  (∀ (R a q B : ℕ) (P : List ℕ) (s : NatState),Input R a q B P s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 12*P.length+5 ∧ BEval R program s cost d ∧
      d.mem 1=finalRadix B P ∧ d.mem 59=q ∧ d.mem 60=q+6*P.length ∧
      (∀ w : ℕ→ℕ,wordsAt d.mem q (records w (items P))) ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,j∉scratch → (j < q ∨ q+6*P.length ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeQueryLetterDescriptors


