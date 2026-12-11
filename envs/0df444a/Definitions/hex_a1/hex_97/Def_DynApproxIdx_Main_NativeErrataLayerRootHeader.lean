-- Prove2me | Definitions.hex_a1.hex_97.Def_DynApproxIdx_Main_NativeErrataLayerRootHeader
-- name    : DynApproxIdx_Main_NativeErrataLayerRootHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:47:35.468761+00:00
-- url     : https://prove2.me/theorems/a1974d25-29f8-5bfa-936d-7e687b8e3f0f
-- title:
--   Initialize the actual caller and sorting fields of an internal errata task
-- statement:
--   The constructor reads the task row bank and population, saves pending stack controls, and publishes the sort and original-reference fields.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_ec.Def_DynApproxIdx_Main_NativeErrataSortTaskHeader

namespace DynApproxIdx.Main.NativeErrataLayerRootHeader
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def baseRegisters : List ℕ := [6,60,53]
def stackRegisters : List ℕ := [59,61]
def depthRegisters : List ℕ := [6,53,52]
def sortRegisters : List ℕ := [60,53,52]
def source := cmds [.set 8 (reg 51),.set 9 (reg 52)]
def recordRoot := Cmd.seq (NativeErrataSortTaskHeader.switch)
  (.seq (NativeErrataCallFrame.save 13 sortRegisters) (.seq (NativeErrataCallFrame.save 25 [52])
    (.seq (NativeErrataCallFrame.save 31 [51]) NativeErrataSortTaskHeader.recover)))
def program := Cmd.seq (NativeErrataCallFrame.restore 96 baseRegisters)
  (.seq (NativeErrataCallFrame.save 30 stackRegisters) (.seq (NativeErrataCallFrame.save 32 depthRegisters)
    (.seq (NativeErrataCallFrame.save 13 [51]) (.seq (NativeErrataCallFrame.save 41 [51]) (.seq source recordRoot)))))

def Apart (frame g j : ℕ) :=
  j≠frame+13 ∧ j≠frame+41 ∧ (j<frame+30 ∨ frame+35≤j) ∧ (j<g+13 ∨ g+16≤j) ∧ j≠g+25 ∧ j≠g+31

def Controls (frame g src dst table n base top : ℕ) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 6=g ∧ u.mem 60=src ∧ u.mem 8=table ∧ u.mem 9=n ∧
  wordsAt u.mem (frame+30) [base,top] ∧ wordsAt u.mem (frame+32) [g,dst,n] ∧ u.mem (frame+13)=table ∧ u.mem (frame+41)=table ∧
  wordsAt u.mem (g+13) [src,dst,n] ∧ u.mem (g+25)=n ∧ u.mem (g+31)=table

def Spec : Prop :=
  (∀ (R frame g src dst table n base top : ℕ) (s : NatState),128 ≤ frame → frame+99<R → frame+99≤g → g+32<R →
    (∀j∈[src,dst,table,n,base,top],j<R) → wordsAt s.mem (frame+96) [g,src,dst] → s.mem 51=table → s.mem 52=n →
    NativeErrataTaskStackIO.layout base top frame s →
    ∃ d,BEval R program s 20 d ∧ Controls frame g src dst table n base top d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → Apart frame g j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataLayerRootHeader


