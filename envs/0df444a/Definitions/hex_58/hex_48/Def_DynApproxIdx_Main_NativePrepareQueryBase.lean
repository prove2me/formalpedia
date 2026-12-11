-- Prove2me | Definitions.hex_58.hex_48.Def_DynApproxIdx_Main_NativePrepareQueryBase
-- name    : DynApproxIdx_Main_NativePrepareQueryBase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:54.392258+00:00
-- url     : https://prove2.me/theorems/5848c67f-66e7-5996-969b-bcc576b1eb2a
-- title:
--   Prepare a query’s actual transient base and temporary name table
-- statement:
--   The native pipeline consumes the real pattern, interns its letters, constructs a balanced base tree and keeps the raw pattern available for exact fallback. It returns the updated temporary dictionary and a vocabulary that spells the exact original pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeBuildQueryBase

namespace DynApproxIdx.Main.NativePrepareQueryBase
open RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (Sound flatten)
open SignatureArena (optionPlaced)
open NativeQueryLetterDescriptors (items finalRadix)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (wordCharge)
open NativeReplacementTree (wordsPerRow ticksPerRow)
open NativeBuildQueryBase (tree)

def work (t : Table) (P : List ℕ) := NativeInternQueryLetters.work t P+ticksPerRow P.length*P.length+6
def reserved (t : Table) (P : List ℕ) := wordCharge (count t+P.length)*P.length+wordsPerRow P.length*P.length
def program := Cmd.seq NativeInternQueryLetters.program NativeBuildQueryBase.program

structure Input (R a q B top p frame bits : ℕ) (P tail : List ℕ) (t : Table) (L : List ParseSymbol) (s : NatState) : Prop where
  ingress : NativeInternQueryLetters.Input R a q B top p P tail t s
  source : top+reserved t P ≤ a
  bands : q+6*P.length ≤ frame ∧ frame+3 ≤ bits ∧ bits+count t+P.length < R
  names : models t L
  countFit : count t+P.length+2 < R
  frameAt : s.mem 63=frame ∧ wordsAt s.mem frame [q,bits]
  zeroBits : ∀id < count t+P.length,s.mem (bits+id)=0

def Spec : Prop :=
  (∀ (R a q B top p frame bits : ℕ) (P tail : List ℕ) (t : Table) (L : List ParseSymbol) (s : NatState),
    Input R a q B top p frame bits P tail t L s →
    ∃ (cost endAt : ℕ) (d : NatState) (L' : List ParseSymbol),cost ≤ work t P ∧ endAt ≤ top+reserved t P ∧
      BEval R program s cost d ∧ d.mem 6=endAt ∧ d.mem 63=frame ∧
      optionPlaced (finalRadix B P) R endAt d 50 (tree t P) ∧
      optionPlaced (finalRadix B P) R endAt d (frame+2) (pack t (items P)).2 ∧ Sound orderOps (tree t P) ∧
      L <+: L' ∧ models (pack t (items P)).2 L' ∧ spells L' ((flatten (tree t P)).map Prod.snd) (P.map ParseSymbol.letter) ∧
      L'.length ≤ L.length+P.length ∧ wordsAt d.mem a P ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,128 ≤ j → j≠frame+2 → (j < top ∨ endAt ≤ j) → (j < a ∨ a+P.length ≤ j) →
        (j < q ∨ q+6*P.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePrepareQueryBase


