-- Prove2me | Definitions.hex_6a.hex_0a.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBaseRadix
-- name    : DynApproxIdx_Main_NativePublishMeasuredQueryBaseRadix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:32:24.520462+00:00
-- url     : https://prove2.me/theorems/6a0ac771-2d0c-5525-8732-0dc4b71c9099
-- title:
--   Retain the comparison radix across measured query initialization
-- statement:
--   The row-zero publisher retains the exact enlarged comparison radix in its physical caller frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_85.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBase

namespace DynApproxIdx.Main.NativePublishMeasuredQueryBaseRadix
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

open NativePublishMeasuredQueryBase (Input Preserved program row)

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
      d.mem 1=B ∧ d.mem (f+30)=B ∧ d.mem 50=dict ∧ optionPlaced B R (top+nodes) d 50 (pack t (items P)).2 ∧
      d.mem 57=sourceA U H+3*P.length ∧ d.mem 58=sourceA U H ∧ d.mem 59=sourceA U H+U ∧
      d.mem 60=sourceA U H+U ∧ d.mem 62=FixedScaleController.rowAddress (directory U H) 0 ∧ d.mem 63=f ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,Preserved R B U H top nodes t P j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativePublishMeasuredQueryBaseRadix


