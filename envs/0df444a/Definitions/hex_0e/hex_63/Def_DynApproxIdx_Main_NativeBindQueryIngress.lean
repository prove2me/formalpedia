-- Prove2me | Definitions.hex_0e.hex_63.Def_DynApproxIdx_Main_NativeBindQueryIngress
-- name    : DynApproxIdx_Main_NativeBindQueryIngress
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:42:49.178793+00:00
-- url     : https://prove2.me/theorems/0e6319be-2c3b-5e09-a8c1-3bbc210f9cf5
-- title:
--   Bind the actual raw query ingress and parse controls
-- statement:
--   The word RAM computes the transient pattern, named-row, width, and control bands from the physical fixed-scale header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_58.hex_48.Def_DynApproxIdx_Main_NativePrepareQueryBase
import Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena
import Definitions.hex_7d.hex_93.Def_DynApproxIdx_Main_NativeQueryInputHeader

namespace DynApproxIdx.Main.NativeBindQueryIngress
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header setAll)
open NativeNumericFormation (wordsAt)
open FixedScaleQueryArena (top limit frame journal)

def raw (U H : ℕ) := 75*limit U H
def named (U H : ℕ) := 77*limit U H
def zeroSide (U H : ℕ) := 81*limit U H
def names (U H : ℕ) := U/(16*(H+1))
def height (H : ℕ) := 2*H+2

def values : List (ℕ×Expr) :=
  [(40,.load (.lit (header+7))),(41,.load (.lit (header+5))),
    (42,(113+2*reg 41)*reg 40),(43,reg 40/(16*(reg 41+1))),
    (44,2*reg 41+2),(45,0),(46,81*reg 42),
    (16,75*reg 42),(17,77*reg 42),(63,80*reg 42),
    (6,reg 42-reg 40),(47,reg 42-3*reg 40),
    (50,.load (.lit (header+9))),(1,.load (.lit (header+10)))]
def registers := values.map Prod.fst
def program := Cmd.seq (setAll values)
  (.seq (NativeErrataCallFrame.save 0 [17,46])
    (.seq (NativeErrataCallFrame.save 16 [47]) (NativeErrataCallFrame.save 24 [45,41,40,43,44])))
def written (f i : ℕ) : Prop := i=f ∨ i=f+1 ∨ i=f+16 ∨ (f+24 ≤ i ∧ i < f+29)

structure Image (U H B p : ℕ) (s : NatState) : Prop where
  registersAt : s.mem 16=raw U H ∧ s.mem 17=named U H ∧ s.mem 6=top U H ∧ s.mem 1=B ∧ s.mem 50=p
  frameAt : s.mem 63=frame U H
  arguments : wordsAt s.mem (frame U H) [named U H,zeroSide U H]
  logging : s.mem (frame U H+16)=journal U H
  levels : wordsAt s.mem (frame U H+24) [0,H,U,names U H,height H]

def Spec : Prop :=
  (∀ (R U H B p : ℕ) (s : NatState),256 ≤ U → 82*limit U H+32 < R → B < R → p < R →
    s.mem (header+7)=U → s.mem (header+5)=H → s.mem (header+9)=p → s.mem (header+10)=B →
    ∃ d,BEval R program s 22 d ∧ Image U H B p d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉registers → ¬written (frame U H) i → d.mem i=s.mem i) ∧ program.room ∧
  ∀ (U H m : ℕ),256 ≤ U → 6*m ≤ U →
    16*(H+1)*names U H ≤ U ∧
    top U H < limit U H ∧ raw U H+m ≤ FixedScaleQueryArena.sourceA U H ∧
    FixedScaleQueryArena.sourceA U H+U ≤ named U H ∧ named U H+6*m ≤ FixedScaleQueryArena.sourceB U H ∧
    FixedScaleQueryArena.sourceB U H+U ≤ frame U H ∧ frame U H+32 ≤ zeroSide U H ∧
    zeroSide U H+names U H ≤ 82*limit U H
end DynApproxIdx.Main.NativeBindQueryIngress


