-- Prove2me | Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
-- name    : DynApproxIdx_Main_NativeEnterRejectedMode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:01:03.590032+00:00
-- url     : https://prove2.me/theorems/d5c74773-9a8f-59b4-aedc-8176966c1e60
-- title:
--   Initialize the shared exact-fallback frame after rejecting the parse
-- statement:
--   The native transition reads the actual source root and scale and derives the fallback array and edit pointers from the existing inverse plane. Only the now inactive parser frame changes above the low registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit

namespace DynApproxIdx.Main.NativeEnterRejectedMode
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)

def width (U : ℕ) := 68*U
def middle (U : ℕ) := 69*U+8
def descriptor (U : ℕ) := 69*U+16
def pattern (U inv : ℕ) := inv+U
def snapshot (U inv : ℕ) := inv+2*U
def scratch (U inv : ℕ) := inv+3*U
def config (U inv root : ℕ) := [pattern U inv,snapshot U inv,scratch U inv,root,inv,width U,middle U,descriptor U]

def arena := Expr.load (.lit (header+7))
def root := Expr.load (.lit directory)
def slots : List (ℕ×Expr) :=
  [(63,.lit base),(42,arena),(43,reg 48+reg 42),(44,reg 48+2*reg 42),(45,reg 48+3*reg 42),
    (46,root),(47,68*reg 42),(58,69*reg 42+8),(59,69*reg 42+16)]
def registers : List ℕ := [43,44,45,46,48,47,58,59]
/-- Enter after the current edit has finished and the sticky flag is one.
The old parser controls and the fallback image may use the same frame words. -/
def program := Cmd.seq (FixedScaleController.setAll slots) (NativeErrataCallFrame.save 0 registers)

structure Input (R U inv live : ℕ) (s : NatState) : Prop where
  arena : s.mem (header+7)=U
  inverse : s.mem 48=inv
  root : s.mem directory=live
  rejected : s.mem flagCell=1
  scale : 256 ≤ U
  region : descriptor U+6 ≤ inv ∧ scratch U inv+28 < R
  rootFit : live < R

def Spec : Prop :=
  (∀ (R U inv live : ℕ) (s : NatState), Input R U inv live s →
    ∃ d, BEval R program s 17 d ∧ wordsAt d.mem base (config U inv live) ∧ d.mem flagCell=1 ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < base ∨ base+8 ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeEnterRejectedMode


