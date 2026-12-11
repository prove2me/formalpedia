-- Prove2me | Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences
-- name    : DynApproxIdx_Main_NativeCopyCatalogReferences
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:46.691975+00:00
-- url     : https://prove2.me/theorems/fa75e055-5b92-5e3a-84a5-d9feee92d22d
-- title:
--   Copy a physical catalog reference array into a disjoint sort bank
-- statement:
--   The copy preserves the original reference order, including empty inputs, and writes the exact separate lexical sorting view in linear time.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection

namespace DynApproxIdx.Main.NativeCopyCatalogReferences
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)

def copy := Cmd.store (reg 60+reg 62) (.load (reg 8+reg 62))
def loop := Cmd.whileLt (reg 62) (reg 9) (.seq copy (incr 62))
def program := Cmd.seq (.set 62 0) loop

def Spec : Prop :=
  (∀ (R src dst : ℕ) (refs : List ℕ) (s : NatState),
    128 ≤ src → 128 ≤ dst → src+refs.length < R → dst+refs.length < R → (src+refs.length ≤ dst ∨ dst+refs.length ≤ src) →
    s.mem 8=src → s.mem 9=refs.length → s.mem 60=dst → wordsAt s.mem src refs → (∀ p∈refs,p < R) →
    ∃ d,BEval R program s (3*refs.length+2) d ∧ wordsAt d.mem dst refs ∧ wordsAt d.mem src refs ∧ d.mem 62=refs.length ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j≠62 → (j < dst ∨ dst+refs.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeCopyCatalogReferences


