-- Prove2me | Definitions.hex_f4.hex_3b.Def_DynApproxIdx_Main_NativeEnterScopedQuery
-- name    : DynApproxIdx_Main_NativeEnterScopedQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T07:48:27.761605+00:00
-- url     : https://prove2.me/theorems/f43b4e07-f69f-5e0d-8ac0-c92ab2a01f83
-- title:
--   Enter a fixed-scale query with a scoped transient dictionary
-- statement:
--   The query entry interns the actual pattern letters, builds the measured base tree, publishes directory row zero and the width plane, and leaves the transient dictionary confined to the permanent and transient source regions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_23.Def_DynApproxIdx_Main_NativeEnterMeasuredQuery
import Definitions.hex_a3.hex_2c.Def_DynApproxIdx_Main_NativeQueryDictionaryScope

namespace DynApproxIdx.Main.NativeEnterScopedQuery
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

open NativeEnterMeasuredQuery (Input program)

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
      d.mem 1=finalRadix B P ∧ d.mem (f+30)=finalRadix B P ∧ d.mem 50=dict ∧ optionPlaced (finalRadix B P) R (top U H+words+nodes) d 50 (pack t (items P)).2 ∧
      d.mem 57=sourceA U H+3*P.length ∧ d.mem 58=sourceA U H ∧ d.mem 59=sourceA U H+U ∧
      d.mem 60=sourceA U H+U ∧ d.mem 62=rowAddress (directory U H) 0 ∧ d.mem 63=f ∧
      wordsAt d.mem (f+24) [0,H,U,names U H,height H] ∧ d.mem (f+16)=journal U H ∧
      d.mem NativeQueryInputHeader.lengthCell=P.length ∧ d.mem NativeQueryInputHeader.tagCell=tag ∧
      wordsAt d.mem (raw U H) P ∧ d.input=tail ∧ d.output=s.output ∧
      NativeQueryDictionaryScope.Image U (top U H) d 50 (pack t (items P)).2 ∧
      (∀i,161 ≤ i → i < top U H → d.mem i=s.mem i)) ∧ program.room
end DynApproxIdx.Main.NativeEnterScopedQuery


