-- Prove2me | Definitions.hex_b6.hex_0d.Def_DynApproxIdx_Main_NativeSampledLayerPopulation
-- name    : DynApproxIdx_Main_NativeSampledLayerPopulation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:06:26.080933+00:00
-- url     : https://prove2.me/theorems/b60dba40-5f9b-5973-940d-ed5623120621
-- title:
--   Read the population of a whole measured query layer
-- statement:
--   The measured root is zero only for an empty row list. A nonempty root carries the exact number of emitted rows in its physical count field.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9e.hex_b2.Def_DynApproxIdx_Main_NativeRetainSampledQueryLayer

namespace DynApproxIdx.Main.NativeSampledLayerPopulation
open RangeTree.RAM
open OrderedNameTable (orderOps)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass)
open NativeReplacementTree (Row build)
open NativeMeasuredSplice (Arena Result)
open SignatureArena (optionPlaced)

def Spec : Prop :=
  ∀ (mode : Pass) (a : Arena) (top words : ℕ) (done : Finset ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List Row) (s : NatState),
      Result mode a top words (splice orderOps none 0 0 (build w side rs)) done s →
      let root:=s.mem 54
      (root=0 ∧ rs=[]) ∨ (128 ≤ root ∧ root+13 ≤ top+words ∧ s.mem (root+12)=rs.length)
end DynApproxIdx.Main.NativeSampledLayerPopulation


