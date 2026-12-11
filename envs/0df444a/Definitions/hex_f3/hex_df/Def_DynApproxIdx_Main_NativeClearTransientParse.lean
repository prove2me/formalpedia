-- Prove2me | Definitions.hex_f3.hex_df.Def_DynApproxIdx_Main_NativeClearTransientParse
-- name    : DynApproxIdx_Main_NativeClearTransientParse
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:48:38.212027+00:00
-- url     : https://prove2.me/theorems/f3df915a-3e1c-5335-9aab-d08cfac66f5d
-- title:
--   Reset transient query tree and companion arenas
-- statement:
--   Clear the actually used transient source words and both corresponding companion intervals before the next query.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main.NativeClearTransientParse
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open MeasuredSpliceCompanion (base)
open NativeNumericFormation (wordsAt)

def step := Cmd.seq (.store (reg 38) 0) (.set 38 (reg 38+1))
def clear := Cmd.whileLt (reg 38) (reg 39) step
def args (offset : Expr) (stride : ℕ) :=
  FixedScaleController.setAll [(38,offset+(reg 40*Expr.lit stride)),(39,offset+(reg 41*Expr.lit stride))]
def wipe (offset : Expr) (stride : ℕ) := Cmd.seq (args offset stride) clear
def body := Cmd.seq (wipe 0 1) (.seq (wipe (reg 42) 32) (wipe (reg 43) 32))
def regs : List ℕ := [38,39]

def InRange (lo hi C D i : ℕ) :=
  (lo ≤ i ∧ i < hi) ∨ (base C lo ≤ i ∧ i < base C hi) ∨ (base D lo ≤ i ∧ i < base D hi)

def Input (R lo hi C D : ℕ) (s : NatState) : Prop :=
  128 ≤ lo ∧ lo ≤ hi ∧ hi < R ∧ C < R ∧ D < R ∧ base C hi < R ∧ base D hi < R ∧
  s.mem 40=lo ∧ s.mem 41=hi ∧ s.mem 42=C ∧ s.mem 43=D

def Spec : Prop :=
  (∀ (R lo hi : ℕ) (s : NatState),128 ≤ lo → lo ≤ hi → hi < R → s.mem 38=lo → s.mem 39=hi →
    ∃ d,BEval R clear s (3*(hi-lo)+1) d ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀i,lo ≤ i → i < hi → d.mem i=0) ∧
      ∀i,i≠38 → (i < lo ∨ hi ≤ i) → d.mem i=s.mem i) ∧
  (∀ (R lo hi C D : ℕ) (s : NatState),Input R lo hi C D s →
    ∃ d,BEval R body s (195*(hi-lo)+9) d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀i,InRange lo hi C D i → d.mem i=0) ∧
      ∀i,i∉regs → ¬InRange lo hi C D i → d.mem i=s.mem i) ∧ body.room
end DynApproxIdx.Main.NativeClearTransientParse


