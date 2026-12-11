-- Prove2me | Definitions.hex_b6.hex_97.Def_DynApproxIdx_Main_NativeQueryBaseImage
-- name    : DynApproxIdx_Main_NativeQueryBaseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:52:14.53961+00:00
-- url     : https://prove2.me/theorems/b697c5e7-f60d-5391-9332-c214d744985c
-- title:
--   Keep the actual named query base descriptors and radix
-- statement:
--   The native base builder retains the temporary radix, raw pattern words and exact packed letter descriptors alongside the real tree and dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_58.hex_48.Def_DynApproxIdx_Main_NativePrepareQueryBase

namespace DynApproxIdx.Main.NativeQueryBaseImage
open RangeTree.RAM
open OrderedNameTable (Table orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (Sound flatten)
open SignatureArena (optionPlaced)
open NativeQueryLetterDescriptors (items finalRadix)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (named)
open NativeReplacementTree (wordsPerRow ticksPerRow)
open NativeBuildQueryBase (Input program tree unitWidth)

def Build : Prop :=
  (∀ (R B top a q frame bits dict : ℕ) (t : Table) (L : List ParseSymbol) (P : List ℕ) (s : NatState),
    Input R B top a q frame bits dict t L P s →
    ∃ (cost words : ℕ) (d : NatState) (L' : List ParseSymbol),cost ≤ ticksPerRow P.length*P.length+6 ∧
      words ≤ wordsPerRow P.length*P.length ∧ BEval R program s cost d ∧
      d.mem 6=top+words ∧ d.mem 1=s.mem 1 ∧ d.mem 63=frame ∧ d.mem (frame+2)=dict ∧
      optionPlaced B R (top+words) d 50 (tree t P) ∧ optionPlaced B R (top+words) d (frame+2) (pack t (items P)).2 ∧
      Sound orderOps (tree t P) ∧
      L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' ((flatten (tree t P)).map Prod.snd) (P.map ParseSymbol.letter) ∧
      spells L' (pack t (items P)).1 (P.map ParseSymbol.letter) ∧
      L'.length ≤ L.length+P.length ∧
      wordsAt d.mem a P ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → j≠frame+2 → (j < top ∨ top+words ≤ j) → d.mem j=s.mem j) ∧ program.room

def Prepare : Prop :=
  (∀ (R a q B top p frame bits : ℕ) (P tail : List ℕ) (t : Table) (L : List ParseSymbol) (s : NatState),
    NativePrepareQueryBase.Input R a q B top p frame bits P tail t L s →
    ∃ (cost endAt : ℕ) (d : NatState) (L' : List ParseSymbol),cost ≤ NativePrepareQueryBase.work t P ∧ endAt ≤ top+NativePrepareQueryBase.reserved t P ∧
      BEval R NativePrepareQueryBase.program s cost d ∧ d.mem 1=finalRadix B P ∧ d.mem 6=endAt ∧ d.mem 63=frame ∧
      optionPlaced (finalRadix B P) R endAt d 50 (tree t P) ∧
      optionPlaced (finalRadix B P) R endAt d (frame+2) (pack t (items P)).2 ∧ Sound orderOps (tree t P) ∧
      L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' ((flatten (tree t P)).map Prod.snd) (P.map ParseSymbol.letter) ∧
      spells L' (pack t (items P)).1 (P.map ParseSymbol.letter) ∧
      L'.length ≤ L.length+P.length ∧ wordsAt d.mem a P ∧ wordsAt d.mem q (named unitWidth t (items P)) ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,128 ≤ j → j≠frame+2 → (j < top ∨ endAt ≤ j) → (j < a ∨ a+P.length ≤ j) →
        (j < q ∨ q+6*P.length ≤ j) → d.mem j=s.mem j) ∧ NativePrepareQueryBase.program.room
end DynApproxIdx.Main.NativeQueryBaseImage


