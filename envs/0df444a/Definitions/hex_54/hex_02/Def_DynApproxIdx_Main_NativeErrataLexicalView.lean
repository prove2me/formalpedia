-- Prove2me | Definitions.hex_54.hex_02.Def_DynApproxIdx_Main_NativeErrataLexicalView
-- name    : DynApproxIdx_Main_NativeErrataLexicalView
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:23.832074+00:00
-- url     : https://prove2.me/theorems/5402e6da-0830-5eda-85be-a48fed254ce2
-- title:
--   Build a separate stable lexical view without changing original catalog references
-- statement:
--   The native program copies the original references, stably sorts the independent banks, and publishes the actual final bank pointer for majority search.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences
import Definitions.hex_87.hex_2a.Def_DynApproxIdx_Main_NativeStableCatalogSort
import Definitions.hex_e0.hex_e5.Def_DynApproxIdx_Main_NativeErrataRebindMajority

namespace DynApproxIdx.Main.NativeErrataLexicalView
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass
open NativeRopePrefix (put value)

def publish := put 24 (value 13)
def program (cmp : Cmd) := Cmd.seq NativeCopyCatalogReferences.program (.seq (NativeSortCatalog.program cmp) publish)

def Protected (m : Model) (src dst n j : ℕ) :=
  m.held j ∧ ¬NativeCatalogSortPass.control m j ∧ outside src n j ∧ outside dst n j

structure Input (m : Model) (original src dst : ℕ) (refs : List ℕ) (s : NatState) : Prop where
  low : 128 ≤ original
  endFit : original+refs.length < m.R
  headerRoom : m.g+32 < m.R
  addresses : Fit m src dst refs.length
  twice : 2*(refs.length+1) < m.R
  source : s.mem 8=original ∧ s.mem 9=refs.length ∧ s.mem 60=src ∧ s.mem (m.g+31)=original
  originalAt : wordsAt s.mem original refs
  values : ∀j∈refs,j < m.R
  disjoint : src+refs.length ≤ original ∨ original+refs.length ≤ src
  countAt : s.mem (m.g+25)=refs.length
  keepSize : Protected m src dst refs.length (m.g+25)
  headerAway : outside src refs.length (m.g+24) ∧ outside dst refs.length (m.g+24)
  keepOriginal : ∀ j,original ≤ j → j ≤ original+refs.length → Protected m src dst refs.length j ∧ j≠m.g+24 ∧ j≠m.g+25
  keepBase : Protected m src dst refs.length (m.g+31)
  stable : Stable m
  oracle : Oracle m
  ready : ∀u,(∀j,j≠62 → outside src refs.length j → u.mem j=s.mem j) → NativeSortCatalog.Ready m src dst refs.length u

def Spec : Prop :=
  (∀ (m : Model) (original src dst : ℕ) (refs : List ℕ) (s : NatState),Input m original src dst refs s →
    ∃ (cost base : ℕ) (d : NatState) (ord : List ℕ),
      cost ≤ 3*refs.length+5+NativeSortCatalog.Rate m refs.length*Nat.clog 2 (max 1 refs.length) ∧
      BEval m.R (program m.compare) s cost d ∧ d.mem 6=m.g ∧ d.mem (m.g+24)=base ∧ d.mem (m.g+25)=refs.length ∧
      d.mem (m.g+31)=original ∧ (base=src ∨ base=dst) ∧ ord.Perm refs ∧ NativeSortCatalog.ordered m ord ∧
      ord=refs.mergeSort (fun x y=>decide (m.key x ≤ m.key y)) ∧ wordsAt d.mem base ord ∧ wordsAt d.mem original refs ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠m.g+24 → j≠m.g+25 → Protected m src dst refs.length j → d.mem j=s.mem j) ∧
  ∀cmp,cmp.room → (program cmp).room
end DynApproxIdx.Main.NativeErrataLexicalView


