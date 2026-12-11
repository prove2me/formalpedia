-- Prove2me | Definitions.hex_33.hex_23.Def_DynApproxIdx_Main_NativeEnterMeasuredQuery
-- name    : DynApproxIdx_Main_NativeEnterMeasuredQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:15:00.214306+00:00
-- url     : https://prove2.me/theorems/3323f82f-4de0-59e1-b865-4bc6c4cd78a5
-- title:
--   Read the live fixed-scale query and publish the measured first parse row
-- statement:
--   The native query entry reads and interns the actual pattern, constructs its measured base row, and publishes the first run buffer with the exact dictionary and control words. The raw input remains in its ingress band.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_85.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBase
import Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern

namespace DynApproxIdx.Main.NativeEnterMeasuredQuery
open RangeTree.RAM
open OrderedNameTable (Table count valid)
open NumericParsePass (models spells pack)
open NativeQueryLetterDescriptors (items finalRadix)
open NativeBuildQueryBase (tokenRows unitWidth runSide)
open NativeNumericFormation (wordsAt source)
open NativeMeasuredSplice (Healthy Result)
open NativeCompiledParseEdit (allocated duration)
open NativeNumericBatch (wordCharge)
open NativeBindQueryIngress (raw named zeroSide names height)
open FixedScaleQueryArena (top limit frame directory widthPlane sourceA journal)
open NativeConstructMeasuredQueryBase (seed firstTree)
open SignatureArena (encode optionPlaced)
open NativePatchRelay (spelling)
open FixedScaleController (header rowAt rowAddress)

def program := Cmd.seq NativeQueryInputHeader.save (.seq NativeBindQueryIngress.program
  (.seq NativeInternQueryLetters.program (.seq (NativeErrataCallFrame.save 2 [50])
    NativePublishMeasuredQueryBase.program)))

structure Input (R B U H p tag : ℕ) (t : Table) (L : List ParseSymbol) (P tail : List ℕ) (s : NatState) : Prop where
  region : 256 ≤ U ∧ 9*P.length ≤ U ∧ 82*limit U H+32 < R
  vocabulary : models t L ∧ L.length+P.length ≤ names U H
  part : 3 ≤ B ∧ B ≤ finalRadix B P ∧ finalRadix B P < R ∧ (finalRadix B P)^3 < R ∧ ∀x∈P,x+1 < R
  readyText : valid t ∧ NativeLetterIngress.rootAt B R U s p (t.map encode) ∧ NativeLetterIngress.highAt s p (t.map encode)
  wordBudget : top U H+wordCharge (count t+P.length)*P.length+
    allocated none 0 0 unitWidth runSide (tokenRows t P) ≤ limit U H
  measures : 2*Nat.log 2 (P.length+1) ≤ height H
  headerWords : s.mem (header+7)=U ∧ s.mem (header+5)=H ∧ s.mem (header+9)=p ∧ s.mem (header+10)=B
  fields : p < R ∧ s.mem 0=P.length ∧ s.mem 4=tag ∧ tag < R
  pending : s.input=P++tail
  widths : NativePatchRelay.widthPlane (widthPlane U H) s.mem L
  virgin : Healthy .runs (seed R (finalRadix B P) U H) (top U H) s.mem ∅
  zeroBits : ∀id < names U H,s.mem (zeroSide U H+id)=0

def Spec : Prop :=
  (∀ (R B U H p tag : ℕ) (t : Table) (L : List ParseSymbol) (P tail : List ℕ) (s : NatState),
    Input R B U H p tag t L P tail s →
    let a:=seed R (finalRadix B P) U H
    let f:=frame U H
    ∃ (cost words nodes root dict : ℕ) (done : Finset ℕ) (L' : List ParseSymbol) (d : NatState),
      cost ≤ NativeInternQueryLetters.work t P+80+duration a none 0 0 unitWidth runSide (tokenRows t P)+10*P.length ∧
      words ≤ wordCharge (count t+P.length)*P.length ∧ nodes ≤ allocated none 0 0 unitWidth runSide (tokenRows t P) ∧
      BEval R program s cost d ∧ Result .runs a (top U H+words) nodes (firstTree t P) done d ∧
      d.mem 54=root ∧ rowAt d.mem (directory U H) 0 (NativePublishMeasuredQueryBase.row U H P.length root) ∧
      L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' (pack t (items P)).1 (P.map ParseSymbol.letter) ∧
      L'.length ≤ L.length+P.length ∧
      NativePatchRelay.widthPlane (widthPlane U H) d.mem L' ∧
      wordsAt d.mem (sourceA U H) (source (spelling L') runSide (pack t (items P)).1) ∧
      d.mem 1=finalRadix B P ∧ d.mem 50=dict ∧ optionPlaced (finalRadix B P) R (top U H+words+nodes) d 50 (pack t (items P)).2 ∧
      d.mem 57=sourceA U H+3*P.length ∧ d.mem 58=sourceA U H ∧ d.mem 59=sourceA U H+U ∧
      d.mem 60=sourceA U H+U ∧ d.mem 62=rowAddress (directory U H) 0 ∧ d.mem 63=f ∧
      wordsAt d.mem (f+24) [0,H,U,names U H,height H] ∧ d.mem (f+16)=journal U H ∧
      d.mem NativeQueryInputHeader.lengthCell=P.length ∧ d.mem NativeQueryInputHeader.tagCell=tag ∧
      wordsAt d.mem (raw U H) P ∧ d.input=tail ∧ d.output=s.output) ∧ program.room
end DynApproxIdx.Main.NativeEnterMeasuredQuery


