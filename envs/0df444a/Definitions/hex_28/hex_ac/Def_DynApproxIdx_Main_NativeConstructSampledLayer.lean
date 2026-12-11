-- Prove2me | Definitions.hex_28.hex_ac.Def_DynApproxIdx_Main_NativeConstructSampledLayer
-- name    : DynApproxIdx_Main_NativeConstructSampledLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:22:31.88677+00:00
-- url     : https://prove2.me/theorems/28acad70-a48c-5254-9a33-cf4f2a01129f
-- title:
--   Construct the measured tree from sampled query descriptors
-- statement:
--   The native program constructs a full measured pattern layer and its companion from a named buffer and materialized side bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_69.hex_71.Def_DynApproxIdx_Main_NativeWholeParseLayer

namespace DynApproxIdx.Main.NativeConstructSampledLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table orderOps)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass wordsAt)
open NativeReplacementTree (Row build)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated duration)
open NativeWholeParseLayer (Binding)
open SignatureArena (observe optionPlaced)

def program (next : Pass) := Cmd.seq NativeBindWholeParseTree.program (NativeCompiledParseEdit.program next)
def budget (next : Pass) (a : Arena) (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :=
  (NativeBindWholeParseTree.program.emit.size+2)*10+
  ((NativeCompiledParseEdit.program next).emit.size+2)*duration a none 0 0 width side rs

structure Input (σ w top q last frame bit : ℕ) (next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) (t : Table) (old : Finset ℕ) (c : Config w) : Prop where
  model : a.R=cap σ ∧ optionPlaced a.B (cap σ) top (observe c) 50 t
  arena : 128 ≤ top ∧ top < cap σ ∧ a.jobs+a.limit ≤ frame ∧ 128 ≤ frame ∧ frame+5 < cap σ
  controls : (c.mem 63).toNat=frame ∧ (c.mem 61).toNat=q ∧ (c.mem 59).toNat=last
  buffer : q < cap σ ∧ last < cap σ
  header : wordsAt (observe c).mem frame [bit,a.C,a.heightBound,a.jobs]
  values : ∀j∈[bit,a.C,a.heightBound,a.jobs],j < cap σ
  assemble : ∀ (v : NatState) (c' : Config w), Binding a frame bit q last (observe c) v → Matches v (view c') →
    NativeCompiledParseEdit.Input next a top q bit none 0 0 width side rs old (observe c')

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
        (∀j,128 ≤ j → j≠frame+4 → (j < top ∨ a.jobs+a.limit≤j) → d.mem j=c.mem j) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeConstructSampledLayer


