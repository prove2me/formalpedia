-- Prove2me | Definitions.hex_6f.hex_e1.Def_DynApproxIdx_Main_NativeRawPrefix
-- name    : DynApproxIdx_Main_NativeRawPrefix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:32:03.003344+00:00
-- url     : https://prove2.me/theorems/6fe1fbbf-4db6-54a1-af79-511bd2a1333e
-- title:
--   Compare the bounded common prefix of raw letter arrays
-- statement:
--   The RAM reads the raw arrays directly, returning a bounded common prefix with fixed scratch and linear time.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main.NativeRawPrefix
open RangeTree.RAM NativeNumericFormation ErrataDivergence
open RangeTree.RAM.Expr (reg)

def charA := Expr.load (reg 16+reg 19+reg 22)
def charB := Expr.load (reg 17+reg 20+reg 22)
def stop := Cmd.set 25 (reg 22)
def next := Cmd.ifLt charA charB stop (.ifLt charB charA stop (incr 22))
def loop := Cmd.whileLt (reg 22) (reg 25) next
def program := cmds [.set 22 0,.set 25 (reg 21),loop]

def Input (R a b p q bound : ℕ) (xs ys : List ℕ) (s : NatState) : Prop :=
  128 ≤ a ∧ 128 ≤ b ∧ a+xs.length < R ∧ b+ys.length < R ∧ p+bound ≤ xs.length ∧ q+bound ≤ ys.length ∧
  (∀x∈xs,x < R) ∧ (∀y∈ys,y < R) ∧ wordsAt s.mem a xs ∧ wordsAt s.mem b ys ∧ s.mem 16=a ∧ s.mem 17=b ∧ s.mem 19=p ∧ s.mem 20=q

def Spec := (∀ (R a b p q bound : ℕ) (xs ys : List ℕ) (s : NatState),Input R a b p q bound xs ys s → s.mem 21=bound →
  ∃ (cost : ℕ) (d : NatState),cost ≤ 4*bound+7 ∧ BEval R program s cost d ∧ d.mem 22=min bound (lcp (xs.drop p) (ys.drop q)) ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠22 → j≠25 → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeRawPrefix


