-- Prove2me | Definitions.hex_0c.hex_ae.Def_DynApproxIdx_Main_NativeContinueSampledQueryFrame
-- name    : DynApproxIdx_Main_NativeContinueSampledQueryFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:05:00.716646+00:00
-- url     : https://prove2.me/theorems/0cae5aca-a98e-5bad-a674-c7cc015232f7
-- title:
--   Publish a sampled query row while preserving disjoint heap words
-- statement:
--   The actual successor preparation keeps every unrelated heap word and the correct row address while it relays widths and sides.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeContinueSampledQueryLayer

namespace DynApproxIdx.Main.NativeContinueSampledQueryFrame
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open OrderedNameTable (Table)
open NumericParsePass (Item pack models spells)
open NativeNumericFormation (wordsAt source)
open NativeNumericBatch (named)
open NativeInternedParsePass (spans)
open NativePatchRelay (widthPlane spelling)
open NativeReplacementTree (namedRows)
open FixedScaleController (PassRow rowAddress rowAt)

open NativeContinueSampledQueryLayer

def regs : List ℕ := [5,46,47,48,50,58,59,60,61,62]

def Protected (D j dst wb : ℕ) (t : Table) (rows : List Item) (i : ℕ) : Prop :=
  i∉regs ∧ i∉NativePatchRelay.regs ∧
  (i < rowAddress D j ∨ rowAddress D j+5 ≤ i) ∧
  (i < dst ∨ dst+3*rows.length ≤ i) ∧
  (∀id∈(pack t rows).1,i≠wb+id)

def Spec : Prop :=
  (∀ (R f D j last q wb dst limit dict : ℕ) (r : PassRow) (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table)
    (rows : List Item) (L L' syms : List ParseSymbol) (s : NatState),
    Input R f D j last q wb dst limit dict r w side t rows L L' syms s →
    ∃ d,BEval R (program r.half) s (10*rows.length+20) d ∧
      rowAt d.mem D j r ∧ widthPlane wb d.mem L' ∧
      wordsAt d.mem dst (source (spelling L') side (pack t rows).1) ∧
      d.mem 50=dict ∧ d.mem 57=dst+3*rows.length ∧ d.mem 58=dst ∧ d.mem 59=limit ∧ d.mem 60=limit ∧ d.mem 62=rowAddress D j ∧ d.mem 63=f ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀i,Protected D j dst wb t rows i → d.mem i=s.mem i)) ∧ ∀half,(program half).room
end DynApproxIdx.Main.NativeContinueSampledQueryFrame


