-- Prove2me | Definitions.hex_a5.hex_85.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBase
-- name    : DynApproxIdx_Main_NativePublishMeasuredQueryBase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:13:57.96435+00:00
-- url     : https://prove2.me/theorems/a585ed92-2804-5b23-b1c3-5b6ff8b36263
-- title:
--   Publish row zero and the exact initial run input
-- statement:
--   The RAM builds the actual measured base and writes its directory record, token triples and width table. The radix, dictionary and measured tree remain available for the first compression pass.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_62.hex_b4.Def_DynApproxIdx_Main_NativeConstructMeasuredQueryBase

namespace DynApproxIdx.Main.NativePublishMeasuredQueryBase
open RangeTree.RAM
open OrderedNameTable (Table)
open NumericParsePass (pack)
open NativeQueryLetterDescriptors (items)
open NativeBuildQueryBase (tokenRows unitWidth runSide)
open NativeNumericFormation (wordsAt source)
open NativeMeasuredSplice (Result)
open NativeCompiledParseEdit (duration allocated)
open NativeBindQueryIngress (zeroSide)
open FixedScaleQueryArena (frame directory widthPlane sourceA)
open NativeConstructMeasuredQueryBase (seed firstTree)
open NativePatchRelay (spelling)
open FixedScaleController (PassRow rowAt)
open SignatureArena (optionPlaced)

def row (U H n root : ℕ) : PassRow :=
  ⟨root,n,false,zeroSide U H,FixedScaleQueryArena.companion U H .runs⟩
def program := Cmd.seq (NativeErrataCallFrame.save 30 [1]) (.seq NativeConstructMeasuredQueryBase.program
  (.seq (NativeContinueSampledQueryLayer.program false) (NativeErrataCallFrame.restore 30 [1])))

structure Input (R B U H top dict : ℕ) (t : Table) (L L' : List ParseSymbol) (P : List ℕ) (s : NatState) : Prop where
  measured : NativeConstructMeasuredQueryBase.Input R B U H top dict t L L' P s
  heldRadix : s.mem 1=B
  widths : NativePatchRelay.widthPlane (widthPlane U H) s.mem L
  dictionary : optionPlaced B R top s (frame U H+2) (pack t (items P)).2

def Preserved (R B U H top nodes : ℕ) (t : Table) (P : List ℕ) (j : ℕ) :=
  let f:=frame U H
  128 ≤ j ∧ j≠f+30 ∧ j≠f+4 ∧ ¬NativeBindMeasuredQueryBase.writes f j ∧
  ¬NativeCompiledParseEdit.changed (seed R B U H) top (top+nodes) j ∧
  NativeContinueSeparatedQueryFrame.Protected (directory U H) 0 (sourceA U H) (widthPlane U H) t (items P) j

def Spec : Prop :=
  (∀ (R B U H top dict : ℕ) (t : Table) (L L' : List ParseSymbol) (P : List ℕ) (s : NatState),
    Input R B U H top dict t L L' P s →
    let a:=seed R B U H
    let f:=frame U H
    ∃ (cost nodes root : ℕ) (done : Finset ℕ) (d : NatState),
      cost ≤ 55+duration a none 0 0 unitWidth runSide (tokenRows t P)+10*P.length ∧
      nodes ≤ allocated none 0 0 unitWidth runSide (tokenRows t P) ∧ BEval R program s cost d ∧
      Result .runs a top nodes (firstTree t P) done d ∧ d.mem 54=root ∧
      rowAt d.mem (directory U H) 0 (row U H P.length root) ∧
      NativePatchRelay.widthPlane (widthPlane U H) d.mem L' ∧
      wordsAt d.mem (sourceA U H) (source (spelling L') runSide (pack t (items P)).1) ∧
      d.mem 1=B ∧ d.mem 50=dict ∧ optionPlaced B R (top+nodes) d 50 (pack t (items P)).2 ∧
      d.mem 57=sourceA U H+3*P.length ∧ d.mem 58=sourceA U H ∧ d.mem 59=sourceA U H+U ∧
      d.mem 60=sourceA U H+U ∧ d.mem 62=FixedScaleController.rowAddress (directory U H) 0 ∧ d.mem 63=f ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,Preserved R B U H top nodes t P j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativePublishMeasuredQueryBase


