-- Prove2me | Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeBuildQueryBase
-- name    : DynApproxIdx_Main_NativeBuildQueryBase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:53:16.097464+00:00
-- url     : https://prove2.me/theorems/a567e3eb-25d9-5301-a744-7db301db318b
-- title:
--   Build the transient query base from its actual interned descriptors
-- statement:
--   The native code preserves the temporary dictionary pointer and builds a balanced leaf-order representation of the raw query. The resulting tree spells the pattern under the extended shared vocabulary and leaves the original raw pattern unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_d3.hex_d4.Def_DynApproxIdx_Main_NativeInternQueryLetters
import Definitions.hex_b9.hex_16.Def_DynApproxIdx_Main_NativeQueryLetterModels
import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeBuildQueryBase
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open OrderedNameTable (Table count orderOps valid)
open NumericParsePass (models spells pack)
open MeasuredSequence (Sound flatten)
open SignatureArena (optionPlaced)
open NativeQueryLetterDescriptors (items)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (named)
open NativeReplacementTree (namedRows build entry wordsPerRow ticksPerRow)

def tokenRows (t : Table) (P : List ℕ) := namedRows t (items P)
def unitWidth : ℕ→ℕ := fun _=>1
def runSide : ℕ→Bool := fun _=>false
def tree (t : Table) (P : List ℕ) := build unitWidth runSide (tokenRows t P)

def prepare := Cmd.seq (NativeErrataCallFrame.save 2 [50]) (.seq (NativeErrataCallFrame.restore 0 [58,46]) (.set 57 (reg 59)))
def program := Cmd.seq prepare NativeReplacementTree.program

structure Input (R B top a q frame bits dict : ℕ) (t : Table) (L : List ParseSymbol) (P : List ℕ) (s : NatState) : Prop where
  region : 128 ≤ top ∧ top+wordsPerRow P.length*P.length ≤ a ∧ a+P.length ≤ q ∧ q+6*P.length ≤ frame ∧ frame+3 < R
  bitLayout : top+wordsPerRow P.length*P.length ≤ bits ∧ bits+count t+P.length < R ∧ frame+3 ≤ bits
  sizes : 3 ≤ B ∧ B < R ∧ count t+P.length+2 < R
  arguments : s.mem 6=top ∧ s.mem 63=frame ∧ s.mem 50=dict ∧ s.mem 59=q+6*P.length
  frameAt : wordsAt s.mem frame [q,bits]
  dictionary : optionPlaced B R top s 50 (pack t (items P)).2
  dictionaryFit : dict < R
  model : models t L
  zeroBits : ∀id < count t+P.length,s.mem (bits+id)=0
  raw : wordsAt s.mem a P
  letters : wordsAt s.mem q (named unitWidth t (items P))

def Spec : Prop :=
  (∀ (R B top a q frame bits dict : ℕ) (t : Table) (L : List ParseSymbol) (P : List ℕ) (s : NatState),
    Input R B top a q frame bits dict t L P s →
    ∃ (cost words : ℕ) (d : NatState) (L' : List ParseSymbol),cost ≤ ticksPerRow P.length*P.length+6 ∧
      words ≤ wordsPerRow P.length*P.length ∧ BEval R program s cost d ∧
      d.mem 6=top+words ∧ d.mem 63=frame ∧ d.mem (frame+2)=dict ∧
      optionPlaced B R (top+words) d 50 (tree t P) ∧ optionPlaced B R (top+words) d (frame+2) (pack t (items P)).2 ∧
      Sound orderOps (tree t P) ∧
      L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' ((flatten (tree t P)).map Prod.snd) (P.map ParseSymbol.letter) ∧
      L'.length ≤ L.length+P.length ∧
      wordsAt d.mem a P ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → j≠frame+2 → (j < top ∨ top+words ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeBuildQueryBase


