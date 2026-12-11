-- Prove2me | Definitions.hex_ab.hex_03.Def_DynApproxIdx_Main_NativeMergeFrozenRecords
-- name    : DynApproxIdx_Main_NativeMergeFrozenRecords
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:41:12.815922+00:00
-- url     : https://prove2.me/theorems/ab03f754-569a-56e8-9721-f4ec86808975
-- title:
--   Merge frozen records using their physical coordinate fields
-- statement:
--   The RAM merges reference-offset arrays using the stored coordinates and preserves the immutable packed source. Decoding the result gives the exact abstract merge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_58.hex_5e.Def_DynApproxIdx_Main_NativeNumericTagOrder
import Definitions.hex_ca.hex_88.Def_DynApproxIdx_Main_NativeScanFrozenSource
import Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction

namespace DynApproxIdx.Main.NativeMergeFrozenRecords
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog
open FrozenAnchorBlocks (Ref)
open FrozenAnchorCompaction (Tagged ordered)

def model (R g base count : ℕ) (tag : ℕ → ℕ) : Model :=
  ⟨R,g,NativeNumericTagOrder.program,2,fun j=>[tag (j%count)],
   fun s=>s.mem (g+30)=base ∧ s.mem (g+25)=count ∧ ∀j,j < count → s.mem (base+j)=tag j,
   fun j=>128 ≤ j,fun j=>outside base count j ∧ j≠g+25 ∧ j≠g+30⟩
def program := NativeMergeCatalog.program NativeNumericTagOrder.program

def entry (tag : ℕ→ℕ) (decode : ℕ→Ref) (j : ℕ) : Tagged := (tag j,decode (tag (j+1)))
structure Input (R g base count l r q : ℕ) (tag : ℕ→ℕ) (xs ys : List ℕ) (s : NatState) : Prop where
  shape : 128 ≤ base ∧ base+count < R ∧ 128 ≤ g ∧ g+32 < R ∧ 0 < count
  fit : ∀j,j < count → tag j < R
  separation : g+32 ≤ base ∨ base+count ≤ g
  incidence : (∀j∈xs,j+1 < count) ∧ (∀j∈ys,j+1 < count)
  layout : Layout (model R g base count tag) l r q xs ys
  input : Ready (model R g base count tag) l r q xs ys s

def Spec : Prop :=
  (∀ (R g base count l r q : ℕ) (tag : ℕ→ℕ) (decode : ℕ→Ref) (xs ys : List ℕ) (s : NatState),
    Input R g base count l r q tag xs ys s →
    ∃ (cost : ℕ) (d : NatState) (ids : List ℕ),cost ≤ 1+9*(xs.length+ys.length) ∧ BEval R program s cost d ∧
      ids.map (entry tag decode)=List.merge (xs.map (entry tag decode)) (ys.map (entry tag decode)) ordered ∧
      ids.length=xs.length+ys.length ∧ wordsAt d.mem q ids ∧
      Ready (model R g base count tag) (l+xs.length) (r+ys.length) (q+xs.length+ys.length) [] [] d ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠g+12 → outside q (xs.length+ys.length) j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeMergeFrozenRecords


