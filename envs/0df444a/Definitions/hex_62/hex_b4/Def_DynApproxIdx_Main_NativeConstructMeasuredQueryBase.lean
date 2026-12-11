-- Prove2me | Definitions.hex_62.hex_b4.Def_DynApproxIdx_Main_NativeConstructMeasuredQueryBase
-- name    : DynApproxIdx_Main_NativeConstructMeasuredQueryBase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:02:22.789621+00:00
-- url     : https://prove2.me/theorems/62b4302c-371d-5cdf-b430-6f182fd12775
-- title:
--   Construct the actual measured base row for a fixed-scale query
-- statement:
--   The native RAM constructs the run companion and measured row from the actual named letter descriptors and deterministic zero flags.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2a.hex_46.Def_DynApproxIdx_Main_NativeBindMeasuredQueryBase

namespace DynApproxIdx.Main.NativeConstructMeasuredQueryBase
open RangeTree.RAM
open OrderedNameTable (Table orderOps count)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeQueryLetterDescriptors (items)
open NativeBuildQueryBase (tokenRows unitWidth runSide)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (named)
open NativeReplacementTree (build)
open NativeMeasuredSplice (Healthy Result Enough)
open NativeCompiledParseEdit (allocated duration)
open NativeBindQueryIngress (zeroSide names height)
open FixedScaleQueryArena (arena limit frame widthPlane sourceA directory)
open SignatureArena (optionPlaced)

def seed (R B U H : ℕ) := arena R B U H (height H) .runs
def firstTree (t : Table) (P : List ℕ) :=
  splice orderOps none 0 0 (build unitWidth runSide (tokenRows t P))
def program := Cmd.seq NativeBindMeasuredQueryBase.program (NativeConstructSampledLayer.program .runs)

structure Input (R B U H top dict : ℕ) (t : Table) (L L' : List ParseSymbol) (P : List ℕ) (s : NatState) : Prop where
  size : 256 ≤ U ∧ 9*P.length ≤ U ∧ 82*limit U H+32 < R
  radix : 3 ≤ B ∧ B < R ∧ dict < R
  range : 128 ≤ top ∧ top+allocated none 0 0 unitWidth runSide (tokenRows t P) ≤ limit U H
  measures : 2*Nat.log 2 (P.length+1) ≤ height H
  position : s.mem 6=top ∧ s.mem 63=frame U H ∧ s.mem (NativeQueryInputHeader.lengthCell)=P.length
  frameAt : s.mem (frame U H+2)=dict ∧ s.mem (frame U H+26)=U ∧ s.mem (frame U H+28)=height H
  models : models t L ∧ L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' (pack t (items P)).1 (P.map ParseSymbol.letter)
  vocabulary : L'.length ≤ names U H
  zeroBits : ∀id < names U H,s.mem (zeroSide U H+id)=0
  namedRows : wordsAt s.mem (NativeBindQueryIngress.named U H) (named unitWidth t (items P))
  virgin : Healthy .runs (seed R B U H) top s.mem ∅

def Spec : Prop :=
  (∀ (R B U H top dict : ℕ) (t : Table) (L L' : List ParseSymbol) (P : List ℕ) (s : NatState),
    Input R B U H top dict t L L' P s →
    let a:=seed R B U H
    let f:=frame U H
    ∃ (cost nodes : ℕ) (done : Finset ℕ) (d : NatState),
      cost≤33+duration a none 0 0 unitWidth runSide (tokenRows t P) ∧
      nodes≤allocated none 0 0 unitWidth runSide (tokenRows t P) ∧ BEval R program s cost d ∧
      Result .runs a top nodes (firstTree t P) done d ∧ d.mem 63=f ∧ d.mem (f+4)=dict ∧
      wordsAt d.mem f [zeroSide U H,a.C,a.heightBound,a.jobs] ∧
      wordsAt d.mem (f+17) [directory U H,NativeBindQueryIngress.named U H+6*P.length,widthPlane U H,sourceA U H,sourceA U H+U] ∧
      ((d.mem 54=0 ∧ P=[]) ∨ (128 ≤ d.mem 54 ∧ d.mem 54+13 ≤ top+nodes ∧ d.mem (d.mem 54+12)=P.length)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,128 ≤ i → i≠f+4 → ¬NativeBindMeasuredQueryBase.writes f i →
        ¬NativeCompiledParseEdit.changed a top (top+nodes) i → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeConstructMeasuredQueryBase


