-- Prove2me | Definitions.hex_d3.hex_cf.Def_DynApproxIdx_Main_NativeConstructQueryLayerFrame
-- name    : DynApproxIdx_Main_NativeConstructQueryLayerFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:52:19.721485+00:00
-- url     : https://prove2.me/theorems/d3cf3389-8025-5681-b055-b2bb10396d89
-- title:
--   Preserve the exact measured query-layer heap frame
-- statement:
--   The measured builder preserves every heap word except its specified source, companion and visit-job writes and saved dictionary field.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_28.hex_ac.Def_DynApproxIdx_Main_NativeConstructSampledLayer

namespace DynApproxIdx.Main.NativeConstructQueryLayerFrame
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table orderOps)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass)
open NativeReplacementTree (Row build)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated)
open NativeConstructSampledLayer (Input program budget)
open SignatureArena (observe optionPlaced)

def Spec : Prop :=
  ∀ (σ w top q last frame bit : ℕ) (next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) (t : Table) (old : Finset ℕ) (c : Config w),
      Input σ w top q last frame bit next a width side rs t old c →
      8*((program next).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ), c.pc=pc → At P pc ((program next).emit.code pc) →
      let tree:=splice orderOps none 0 0 (build width side rs)
      ∃ (cost nodes : ℕ) (done : Finset ℕ),
        cost ≤ budget next a width side rs ∧ nodes ≤ allocated none 0 0 width side rs ∧ old⊆done ∧
        let d:=run P η c cost
        d.pc=pc+(program next).emit.size ∧ Result next a top nodes tree done (observe d) ∧
        (d.mem 63).toNat=frame ∧ optionPlaced a.B a.R (top+nodes) (observe d) (frame+4) t ∧
        (∀j,128 ≤ j → j≠frame+4 → ¬NativeCompiledParseEdit.changed a top (top+nodes) j → d.mem j=c.mem j) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeConstructQueryLayerFrame


