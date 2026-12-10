-- Prove2me | Definitions.hex_64.hex_61.Def_DynApproxIdx_Main_NativeSortNumericTags
-- name    : DynApproxIdx_Main_NativeSortNumericTags
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:42:36.943106+00:00
-- url     : https://prove2.me/theorems/6461b6fc-315f-5519-8d85-ba76e52a5dbc
-- title:
--   Sort errata row identifiers and project the selected output bank
-- statement:
--   The RAM sorts row identifiers by their stored tags, reads the actual source-bank register, and projects the tags without losing the association with row identifiers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a8.hex_37.Def_DynApproxIdx_Main_NativeSortCatalog
import Definitions.hex_58.hex_5e.Def_DynApproxIdx_Main_NativeNumericTagOrder
import Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection

namespace DynApproxIdx.Main.NativeSortNumericTags
open RangeTree.RAM
open NativeRopePrefix (value)
open NativeMergeCatalog NativeNumericFormation

def prepare := cmds [.set 16 (value 30),.set 17 (value 13),.set 18 (value 31),.set 1 (value 32)]
def program := Cmd.seq (NativeSortCatalog.program NativeNumericTagOrder.program) (.seq prepare NativeTagProjection.program)

structure Input (m : Model) (src dst a out : ℕ) (tags ids : List ℕ) (s : NatState) : Prop where
  numeric : NativeNumericTagOrder.Input m a tags.length (fun j=>tags[j]!)
  stable : Stable m
  fit : NativeCatalogSortPass.Fit m src dst ids.length
  width : 2*(ids.length+1) < m.R
  header : m.g+34 < m.R
  state : NativeSortCatalog.Ready m src dst ids.length s
  inputIds : wordsAt s.mem src ids
  idsFit : ∀j∈ids,j < tags.length
  outWord : s.mem (m.g+31)=out
  lenWord : s.mem (m.g+32)=ids.length
  preserved : ∀j∈([m.g+31,m.g+32]:List ℕ),m.held j ∧ outside src ids.length j ∧ outside dst ids.length j
  outLow : 128 ≤ out
  outFit : out+ids.length < m.R
  tagSep : out+ids.length ≤ a ∨ a+tags.length ≤ out
  srcSep : out+ids.length ≤ src ∨ src+ids.length ≤ out
  dstSep : out+ids.length ≤ dst ∨ dst+ids.length ≤ out

def Spec : Prop :=
  (∀ (m : Model) (src dst a out : ℕ) (tags ids : List ℕ) (s : NatState),Input m src dst a out tags ids s →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      cost ≤ 8+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+3*ids.length ∧ BEval m.R program s cost d ∧
      (base=src ∨ base=dst) ∧ order.Perm ids ∧ wordsAt d.mem base order ∧
      (NativeTagProjection.values tags order).Pairwise (· ≤ ·) ∧
      wordsAt d.mem out (NativeTagProjection.values tags order) ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=m.g ∧ d.mem 18=out ∧ d.mem 1=ids.length ∧
      ∀j,m.held j → 128 ≤ j → ¬NativeCatalogSortPass.control m j →
        outside src ids.length j → outside dst ids.length j → outside out ids.length j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeSortNumericTags


