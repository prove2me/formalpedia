-- Prove2me | Definitions.hex_59.hex_76.Def_DynApproxIdx_Main_NativeContinueSeparatedQueryFrame
-- name    : DynApproxIdx_Main_NativeContinueSeparatedQueryFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:11:05.860795+00:00
-- url     : https://prove2.me/theorems/5976a39b-c2c6-53a9-9531-25f8ed526cee
-- title:
--   Publish a query row across disjoint source and side planes
-- statement:
--   The physical publication and relay admit width and side tables on either side of the row directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeContinueSampledQueryLayer

namespace DynApproxIdx.Main.NativeContinueSeparatedQueryFrame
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

structure Input (R f D j last q wb dst limit dict : ℕ) (r : PassRow)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table) (rows : List Item) (L L' syms : List ParseSymbol) (s : NatState) : Prop where
  room : 160 < R ∧ 128 ≤ f ∧ f+22 < R ∧ last < R ∧ limit < R ∧ dict < R
  frameAt : s.mem 63=f ∧ wordsAt s.mem f [r.side,r.companion] ∧ s.mem (f+4)=dict ∧
    wordsAt s.mem (f+17) [rowAddress D j,last,wb,dst,limit]
  row : 128 ≤ rowAddress D j ∧ rowAddress D j+5 < R ∧ (∀v∈r.words,v < R) ∧ r.population=rows.length
  root : s.mem 54=r.source ∧ ((r.source=0 ∧ r.population=0) ∨ (128 ≤ r.source ∧ s.mem (r.source+12)=r.population))
  relay : NativePatchRelay.Layout R q dst wb r.side rows.length L'.length ∧ q+6*rows.length=last
  isolated : rowAddress D j+5 ≤ min q dst ∧ rowAddress D j+5 ≤ f ∧
    dst+3*rows.length ≤ f ∧ wb+L'.length ≤ f ∧
    (rowAddress D j+5 ≤ wb ∨ wb+L'.length ≤ rowAddress D j) ∧
    (rowAddress D j+5 ≤ r.side ∨ r.side+L'.length ≤ rowAddress D j)
  keys : models t L ∧ L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 syms ∧
    spans w rows syms ∧ (∀x∈syms,x.spell.length < R)
  source : wordsAt s.mem q (named w t rows)
  widths : widthPlane wb s.mem L
  bits : ∀i∈(pack t rows).1,s.mem (r.side+i)=NativePatchRelay.bit side i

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
end DynApproxIdx.Main.NativeContinueSeparatedQueryFrame


