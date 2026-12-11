-- Prove2me | Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeContinueSampledQueryLayer
-- name    : DynApproxIdx_Main_NativeContinueSampledQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:52:49.961342+00:00
-- url     : https://prove2.me/theorems/f3ebc299-6541-5fa7-b114-fd5c65a1a2c1
-- title:
--   Publish a sampled query row and bind the successor pass
-- statement:
--   The native program publishes the measured pattern row and prepares exact width and side triples for the following parse level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_07.hex_dd.Def_DynApproxIdx_Main_NativePublishTemporaryParseRow
import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeContinueSampledQueryLayer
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

def bind := Cmd.seq (NativeErrataCallFrame.restore 0 [46,48])
  (.seq (NativeErrataCallFrame.restore 4 [50]) (NativeErrataCallFrame.restore 17 [62,60,47,58]))
def cursor := Cmd.set 61 (reg 60-6*Expr.load (reg 62+1))
def nextEnd := Cmd.seq (.set 59 (.load (reg 63+21))) (.set 60 (reg 59))
def program (half : Bool) := Cmd.seq bind (.seq (NativePublishTemporaryParseRow.program half)
  (.seq cursor (.seq NativePatchRelay.program nextEnd)))

structure Input (R f D j last q wb dst limit dict : ℕ) (r : PassRow)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table) (rows : List Item) (L L' syms : List ParseSymbol) (s : NatState) : Prop where
  room : 160 < R ∧ 128 ≤ f ∧ f+22 < R ∧ last < R ∧ limit < R ∧ dict < R
  frameAt : s.mem 63=f ∧ wordsAt s.mem f [r.side,r.companion] ∧ s.mem (f+4)=dict ∧
    wordsAt s.mem (f+17) [rowAddress D j,last,wb,dst,limit]
  row : 128 ≤ rowAddress D j ∧ rowAddress D j+5 < R ∧ (∀v∈r.words,v < R) ∧ r.population=rows.length
  root : s.mem 54=r.source ∧ ((r.source=0 ∧ r.population=0) ∨ (128 ≤ r.source ∧ s.mem (r.source+12)=r.population))
  relay : NativePatchRelay.Layout R q dst wb r.side rows.length L'.length ∧ q+6*rows.length=last
  isolated : rowAddress D j+5 ≤ min q (min wb (min dst r.side)) ∧ rowAddress D j+5 ≤ f ∧
    dst+3*rows.length ≤ f ∧ wb+L'.length ≤ f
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
      d.mem 50=dict ∧ d.mem 57=dst+3*rows.length ∧ d.mem 58=dst ∧ d.mem 59=limit ∧ d.mem 60=limit ∧ d.mem 63=f ∧
      d.input=s.input ∧ d.output=s.output) ∧ ∀half,(program half).room
end DynApproxIdx.Main.NativeContinueSampledQueryLayer


