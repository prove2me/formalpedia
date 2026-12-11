-- Prove2me | Definitions.hex_75.hex_8a.Def_DynApproxIdx_Main_NativeInitSuspendedFrame
-- name    : DynApproxIdx_Main_NativeInitSuspendedFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:14:05.333499+00:00
-- url     : https://prove2.me/theorems/758abd83-1f6b-5524-a6fd-5efc03108787
-- title:
--   Initialize the physical frame of a suspended build
-- statement:
--   The RAM copies the actual virtual register image and initializes the saved program counter, while preserving all disjoint heap words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3a.hex_05.Def_DynApproxIdx_Main_NativeRunIsolatedBuildQuantum
import Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences

namespace DynApproxIdx.Main.NativeInitSuspendedFrame
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def arguments := Cmd.seq (.set 9 128) (.set 60 (reg 63+1))
def reset := Cmd.store (reg 63) 0
def program := Cmd.seq arguments (Cmd.seq NativeCopyCatalogReferences.program reset)
def regs : List ℕ := [9,60,62]

structure Input (R src f : ℕ) (words : List ℕ) (s : NatState) : Prop where
  range : 128 ≤ src ∧ 128 ≤ f ∧ src+128 < R ∧ f+129 < R
  separation : src+128 ≤ f ∨ f+129 ≤ src
  fields : s.mem 8=src ∧ s.mem 63=f
  data : words.length=128 ∧ wordsAt s.mem src words ∧ ∀j∈words,j<R

def Spec : Prop :=
  (∀ (R src f : ℕ) (words : List ℕ) (s : NatState),Input R src f words s →
    ∃ d,BEval R program s 389 d ∧ d.mem f=0 ∧ d.mem 63=f ∧
      wordsAt d.mem (f+1) words ∧ wordsAt d.mem src words ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉regs → (i < f ∨ f+129 ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeInitSuspendedFrame


