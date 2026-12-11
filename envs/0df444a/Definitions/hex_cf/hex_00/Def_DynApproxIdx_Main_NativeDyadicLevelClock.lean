-- Prove2me | Definitions.hex_cf.hex_00.Def_DynApproxIdx_Main_NativeDyadicLevelClock
-- name    : DynApproxIdx_Main_NativeDyadicLevelClock
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:52:47.966825+00:00
-- url     : https://prove2.me/theorems/cf0002b3-8884-5226-a8a4-8ceb3b4b7515
-- title:
--   Compute active builds and the ready dyadic cover row
-- statement:
--   A native fixed-scale level stores its born count, maturity boundary, cover start and launch bit at the next birth. At most two completed birth intervals are still undergoing build or catch-up.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_06.hex_52.Def_DynApproxIdx_Main_DelayedDyadicCover

namespace DynApproxIdx.Main.NativeDyadicLevelClock
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (setAll)

def born (n width : ℕ) := n/width
def mature (n width : ℕ) := born n width-2
def coarse (n width : ℕ) := 2*mature n (2*width)
def launch (n width : ℕ) := born (n+1) width-born n width
def jobs (n width : ℕ) := List.range' (mature n width) (born n width-mature n width)

def program := setAll [(43,reg 40/reg 41),(44,reg 43-2),
  (45,2*(reg 40/(2*reg 41)-2)),(46,(reg 40+1)/reg 41-reg 43)]
def regs : List ℕ := [43,44,45,46]

def Spec : Prop :=
  (∀ (R n width : ℕ) (s : NatState),2 < R → 0 < width → width < R → n+1 < R →
    s.mem 40=n → s.mem 41=width →
    ∃ d,BEval R program s 4 d ∧ d.mem 43=born n width ∧ d.mem 44=mature n width ∧ d.mem 45=coarse n width ∧
      d.mem 46=launch n width ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉regs → d.mem j=s.mem j) ∧
  program.room ∧
  (∀ (n width : ℕ),0 < width →
    (jobs n width).length ≤ 2 ∧
    (∀j,j∈jobs n width ↔ (j+1)*width ≤ n ∧ n < (j+3)*width) ∧
    launch n width = (if (n+1)%width=0 then 1 else 0)) ∧
  ∀ (n level : ℕ),let width:=2^level
    DelayedDyadic.row n level=(List.range' (coarse n width) (mature n width-coarse n width)).map (fun j=>(level,j)) ∧
    coarse n width ≤ mature n width ∧ mature n width ≤ coarse n width+3
end DynApproxIdx.Main.NativeDyadicLevelClock


