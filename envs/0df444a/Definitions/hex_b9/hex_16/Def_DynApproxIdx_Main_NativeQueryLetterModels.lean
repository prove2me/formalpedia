-- Prove2me | Definitions.hex_b9.hex_16.Def_DynApproxIdx_Main_NativeQueryLetterModels
-- name    : DynApproxIdx_Main_NativeQueryLetterModels
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:35.884285+00:00
-- url     : https://prove2.me/theorems/b916990d-7762-5a03-9251-1b4f4be1ccbb
-- title:
--   Identify the names assigned to all raw query letters
-- statement:
--   The native batch interner’s abstract result extends the shared vocabulary and spells the original query letters in submission order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_50.Def_DynApproxIdx_Main_NativeQueryLetterDescriptors

namespace DynApproxIdx.Main.NativeQueryLetterModels
open OrderedNameTable (Table)
open NumericParsePass (models spells pack)
open NativeQueryLetterDescriptors (items)

def Spec : Prop :=
  ∀ (t : Table) (L : List ParseSymbol) (P : List ℕ),models t L →
    let result:=pack t (items P)
    ∃ L', L <+: L' ∧ models result.2 L' ∧ spells L' result.1 (P.map ParseSymbol.letter) ∧
      L'.length≤L.length+P.length
end DynApproxIdx.Main.NativeQueryLetterModels


