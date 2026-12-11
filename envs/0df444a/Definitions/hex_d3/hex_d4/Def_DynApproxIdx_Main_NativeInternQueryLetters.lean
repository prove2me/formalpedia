-- Prove2me | Definitions.hex_d3.hex_d4.Def_DynApproxIdx_Main_NativeInternQueryLetters
-- name    : DynApproxIdx_Main_NativeInternQueryLetters
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:52:42.038762+00:00
-- url     : https://prove2.me/theorems/d3d45d45-73c6-5800-b9cf-d18660c6081e
-- title:
--   Read and intern the physical query pattern into a transient signature dictionary
-- statement:
--   The native pipeline consumes the input pattern once, retains its exact raw words, builds the letter descriptors and interns them into a temporary persistent dictionary with the actual widened radix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_50.Def_DynApproxIdx_Main_NativeQueryLetterDescriptors
import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput

namespace DynApproxIdx.Main.NativeInternQueryLetters
open RangeTree.RAM
open OrderedNameTable (Table count valid)
open NumericParsePass (Item pack)
open SignatureArena (encode)
open NativeQueryLetterDescriptors (items finalRadix)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (wordCharge stepCharge named)

def program := Cmd.seq NativeRawPatternInput.program (.seq NativeQueryLetterDescriptors.program NativeNumericBatch.fill)
def work (t : Table) (P : List ℕ) := (16+stepCharge (count t+P.length))*P.length+8

structure Input (R a q B top p : ℕ) (P tail : List ℕ) (t : Table) (s : NatState) : Prop where
  region : 160 < top ∧ top+wordCharge (count t+P.length)*P.length < a ∧ a+P.length ≤ q ∧ q+6*P.length < R
  slots : s.mem 0=P.length ∧ s.mem 16=a ∧ s.mem 17=q ∧ s.mem 1=B ∧ s.mem 6=top ∧ s.mem 50=p
  radix : 3 ≤ B ∧ finalRadix B P < R ∧ (finalRadix B P)^3 < R ∧ ∀x∈P,x+1 < R
  countFit : count t+P.length+1 < R
  model : valid t
  dictionary : NativeLetterIngress.rootAt B R top s p (t.map encode) ∧ NativeLetterIngress.highAt s p (t.map encode)
  supplied : s.input=P++tail

def Spec : Prop :=
  (∀ (R a q B top p : ℕ) (P tail : List ℕ) (t : Table) (s : NatState),Input R a q B top p P tail t s →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ work t P ∧ words ≤ wordCharge (count t+P.length)*P.length ∧
      BEval R program s cost d ∧ d.mem 6=top+words ∧ d.mem 59=q+6*P.length ∧ d.mem 1=finalRadix B P ∧ d.mem 63=s.mem 63 ∧
      SignatureArena.optionPlaced (finalRadix B P) R (top+words) d 50 (pack t (items P)).2 ∧ valid (pack t (items P)).2 ∧
      wordsAt d.mem a P ∧ (∀w : ℕ→ℕ,wordsAt d.mem q (named w t (items P))) ∧ d.input=tail ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < top ∨ top+words ≤ j) → (j < a ∨ a+P.length ≤ j) →
        (j < q ∨ q+6*P.length ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeInternQueryLetters


