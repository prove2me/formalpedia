-- Prove2me | Definitions.hex_a2.hex_94.Def_DynApproxIdx_Main_NativeInternQueryOrigin
-- name    : DynApproxIdx_Main_NativeInternQueryOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:32:29.541985+00:00
-- url     : https://prove2.me/theorems/a294438f-bac1-5b09-92e9-3c580120e490
-- title:
--   Track the persistent signature records shared by query ingress
-- statement:
--   The raw query letter interner only reuses original dictionary nodes below its fresh allocator. Its new records stay in the transient suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d3.hex_d4.Def_DynApproxIdx_Main_NativeInternQueryLetters
import Definitions.hex_c4.hex_41.Def_DynApproxIdx_Main_NativeNumericBatchProvenance

namespace DynApproxIdx.Main.NativeInternQueryOrigin
open RangeTree.RAM
open OrderedNameTable (Table count valid)
open NumericParsePass (Item pack)
open NativeQueryLetterDescriptors (items finalRadix)
open NativeNumericFormation (wordsAt)
open NativeNumericBatch (wordCharge stepCharge named)
open NativeInternQueryLetters (Input work program)
open SignatureProvenance (optional)

def Spec : Prop :=
  (∀ (R a q B top p : ℕ) (P tail : List ℕ) (t : Table) (s : NatState),Input R a q B top p P tail t s →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ work t P ∧ words ≤ wordCharge (count t+P.length)*P.length ∧
      BEval R program s cost d ∧ d.mem 6=top+words ∧ d.mem 59=q+6*P.length ∧ d.mem 1=finalRadix B P ∧ d.mem 63=s.mem 63 ∧
      SignatureArena.optionPlaced (finalRadix B P) R (top+words) d 50 (pack t (items P)).2 ∧ valid (pack t (items P)).2 ∧
      wordsAt d.mem a P ∧ (∀w : ℕ→ℕ,wordsAt d.mem q (named w t (items P))) ∧ d.input=tail ∧ d.output=s.output ∧
      (∀j,j∈optional d 50 (pack t (items P)).2 → j < top → j∈optional s 50 t) ∧
      (∀j,128 ≤ j → (j < top ∨ top+words ≤ j) → (j < a ∨ a+P.length ≤ j) →
        (j < q ∨ q+6*P.length ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeInternQueryOrigin


