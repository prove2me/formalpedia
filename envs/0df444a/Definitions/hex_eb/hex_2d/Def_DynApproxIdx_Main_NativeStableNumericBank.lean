-- Prove2me | Definitions.hex_eb.hex_2d.Def_DynApproxIdx_Main_NativeStableNumericBank
-- name    : DynApproxIdx_Main_NativeStableNumericBank
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:37.93391+00:00
-- url     : https://prove2.me/theorems/eb2d8455-a18f-54b7-b173-0ec51e113580
-- title:
--   Keep the exact stable rank order through tag projection
-- statement:
--   The numeric sorter materializes the exact stable order and retains the actual selected rank-bank pointer through projection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_64.hex_61.Def_DynApproxIdx_Main_NativeSortNumericTags

namespace DynApproxIdx.Main.NativeStableNumericBank
open RangeTree.RAM NativeMergeCatalog NativeNumericFormation

def Spec : Prop :=
  (∀ (m : Model) (src dst a out : ℕ) (tags ids : List ℕ) (s : NatState),NativeSortNumericTags.Input m src dst a out tags ids s → outside out ids.length (m.g+13) →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      cost ≤ 8+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+3*ids.length ∧ BEval m.R NativeSortNumericTags.program s cost d ∧
      (base=src ∨ base=dst) ∧ order.Perm ids ∧ order=ids.mergeSort (fun a b=>decide (m.key a ≤ m.key b)) ∧ wordsAt d.mem base order ∧
      (NativeTagProjection.values tags order).Pairwise (· ≤ ·) ∧
      wordsAt d.mem out (NativeTagProjection.values tags order) ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=m.g ∧ d.mem (m.g+13)=base ∧ d.mem 18=out ∧ d.mem 1=ids.length ∧
      ∀j,m.held j → 128 ≤ j → ¬NativeCatalogSortPass.control m j →
        outside src ids.length j → outside dst ids.length j → outside out ids.length j → d.mem j=s.mem j) ∧ NativeSortNumericTags.program.room
end DynApproxIdx.Main.NativeStableNumericBank


