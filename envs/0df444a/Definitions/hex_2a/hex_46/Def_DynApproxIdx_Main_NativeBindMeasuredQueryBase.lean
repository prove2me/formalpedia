-- Prove2me | Definitions.hex_2a.hex_46.Def_DynApproxIdx_Main_NativeBindMeasuredQueryBase
-- name    : DynApproxIdx_Main_NativeBindMeasuredQueryBase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:01:42.994718+00:00
-- url     : https://prove2.me/theorems/2a465125-e746-54b2-9620-2a520a52fedd
-- title:
--   Bind row zero to the fixed-scale measured query arena
-- statement:
--   The native RAM recovers the actual transient dictionary, sets the initial descriptor span, and publishes the measured base layout and next row buffer addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0e.hex_63.Def_DynApproxIdx_Main_NativeBindQueryIngress
import Definitions.hex_59.hex_76.Def_DynApproxIdx_Main_NativeContinueSeparatedQueryFrame
import Definitions.hex_28.hex_ac.Def_DynApproxIdx_Main_NativeConstructSampledLayer

namespace DynApproxIdx.Main.NativeBindMeasuredQueryBase
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (setAll)
open FixedScaleQueryArena
open NativeBindQueryIngress (named zeroSide height)
open NativeNumericFormation (wordsAt)

def values : List (ℕ×Expr) :=
  [(50,.load (reg 63+2)),(22,.load (reg 63+26)),(24,.load (reg 63+28)),
    (21,reg 63/80),(61,77*reg 21),(20,.load (.lit NativeQueryInputHeader.lengthCell)),
    (59,reg 61+6*reg 20),(30,81*reg 21),(31,2*reg 21),(32,70*reg 21),
    (33,72*reg 21),(34,74*reg 21),(35,76*reg 21),(36,reg 35+reg 22)]
def regs := values.map Prod.fst
def first := [30,31,24,32]
def next := [33,59,34,35,36]
def program := Cmd.seq (setAll values)
  (.seq (NativeErrataCallFrame.save 0 first) (NativeErrataCallFrame.save 17 next))

def writes (f i : ℕ) := (f ≤ i ∧ i < f+4) ∨ (f+17 ≤ i ∧ i < f+22)

def Spec : Prop :=
  (∀ (R U H m dict : ℕ) (s : NatState),256 ≤ U → 9*m ≤ U → 82*limit U H+32 < R → dict < R →
    let f:=frame U H
    s.mem 63=f → s.mem (f+2)=dict → s.mem (f+26)=U → s.mem (f+28)=height H →
    s.mem NativeQueryInputHeader.lengthCell=m →
    ∃ d,BEval R program s 23 d ∧ d.mem 63=f ∧ d.mem 50=dict ∧
      d.mem 61=named U H ∧ d.mem 59=named U H+6*m ∧
      wordsAt d.mem f [zeroSide U H,companion U H .runs,height H,jobs U H] ∧
      wordsAt d.mem (f+17) [directory U H,named U H+6*m,widthPlane U H,sourceA U H,sourceA U H+U] ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,i ∉ regs → ¬ writes f i → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeBindMeasuredQueryBase


