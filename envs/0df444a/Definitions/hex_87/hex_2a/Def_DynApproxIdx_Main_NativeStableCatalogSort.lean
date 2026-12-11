-- Prove2me | Definitions.hex_87.hex_2a.Def_DynApproxIdx_Main_NativeStableCatalogSort
-- name    : DynApproxIdx_Main_NativeStableCatalogSort
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:37.018679+00:00
-- url     : https://prove2.me/theorems/872a2518-d962-5ca3-8d2c-100e82b7aadf
-- title:
--   Prove the physical catalog sorter matches stable merge sort exactly
-- statement:
--   The alternating native sort produces the exact stable merge-sort order, including unchanged relative order within each equal-key class.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a8.hex_37.Def_DynApproxIdx_Main_NativeSortCatalog

namespace DynApproxIdx.Main.NativeStableCatalogSort
open RangeTree.RAM
open NativeMergeCatalog (Model Stable Oracle)
open NativeCatalogSortPass (Fit)
open NativeSortCatalog (Ready Rate frame ordered)
open NativeNumericFormation (wordsAt)

def equalKey (m : Model) (key : List ℕ) (rows : List ℕ) :=
  rows.filter (fun row=>decide (m.key row=key))

def Spec : Prop :=
  (∀ (m : Model) (src dst : ℕ) (xs : List ℕ) (s : NatState),Stable m → Oracle m →
    Fit m src dst xs.length → 2*(xs.length+1) < m.R → Ready m src dst xs.length s →
    wordsAt s.mem src xs → (∀i∈xs,i < m.R) →
    ∃ (cost base : ℕ) (d : NatState) (out : List ℕ),
      cost ≤ 2+Rate m xs.length*Nat.clog 2 (max 1 xs.length) ∧ BEval m.R (NativeSortCatalog.program m.compare) s cost d ∧
      (base=src ∨ base=dst) ∧ d.mem (m.g+13)=base ∧ d.mem 6=m.g ∧ m.valid d ∧ out.Perm xs ∧ ordered m out ∧
      out=xs.mergeSort (fun a b=>decide (m.key a ≤ m.key b)) ∧ wordsAt d.mem base out ∧
      d.input=s.input ∧ d.output=s.output ∧ frame m src dst xs.length s d) ∧
  ∀cmp,cmp.room → (NativeSortCatalog.program cmp).room
end DynApproxIdx.Main.NativeStableCatalogSort


