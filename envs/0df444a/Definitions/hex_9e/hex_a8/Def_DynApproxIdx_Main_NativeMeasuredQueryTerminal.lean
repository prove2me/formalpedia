-- Prove2me | Definitions.hex_9e.hex_a8.Def_DynApproxIdx_Main_NativeMeasuredQueryTerminal
-- name    : DynApproxIdx_Main_NativeMeasuredQueryTerminal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:48:47.070307+00:00
-- url     : https://prove2.me/theorems/9ea8ed5a-22d9-5dc4-bed9-b602ba0a8985
-- title:
--   Terminal publication from the last measured query layer
-- statement:
--   When the last measured row has population at most one and the row and source words survive the level transition, the three-step publishing command produces the terminal name and decoder bound for the query directory while preserving all unrelated words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_d6.hex_74.Def_DynApproxIdx_Main_NativeMeasuredQueryPublication

namespace DynApproxIdx.Main.NativeMeasuredQueryTerminal
open DynBrooks RangeTree.RAM
open NativeFramedQueryDirectoryStep (Layer LayerResult)
open NativeNumericFormation (Pass)
open NativeFaithfulExtend (vocName vocDec)
open NativeMeasuredQueryDirectory (EndRow)
open FixedScaleQueryArena (frame directory limit)
open FixedScaleController (rowAddress)
open NativePublishQueryTerminal (cell program)
open SignatureArena (observe)

/-- On the successful route the cursor and frame pointers, the last published
row and the allocated source records survive the level bump and the gate. -/
def Preserved (U H : ℕ) (u s : NatState) : Prop :=
  s.mem 62=u.mem 62 ∧ s.mem 63=u.mem 63 ∧
  ∀i,128 ≤ i → i < frame U H → s.mem i=u.mem i

/-- Publish the last row's encoded identifier, using the actual terminal test
and the measured layer output as the source of the identifier. -/
def Spec : Prop :=
  ∀ (R w U H N : ℕ) (q : Layer) (mode : Pass) (η : ℕ→BitVec w)
    (c d : Config w) (names nodes root : ℕ) (done : Finset ℕ) (V : List ParseSymbol)
    (s : NatState),
    256 ≤ U → 82*limit U H+32<R →
    LayerResult q (frame U H) N mode η c d names nodes root done V →
    q.arena.R=R → q.next.D=directory U H → q.next.row=H →
    (d.mem 6).toNat ≤ limit U H → Preserved U H (observe d) s →
    s.mem (rowAddress (directory U H) H+1)≤1 →
    ∃v,BEval R program s 3 v ∧
      EndRow R (cell (frame U H)) (vocName V) (vocDec V)
        (NativeInternedParsePass.symbols mode q.sideSet q.input) v ∧
      v.input=s.input ∧ v.output=s.output ∧
      ∀i,i≠50 → i≠cell (frame U H) → v.mem i=s.mem i
end DynApproxIdx.Main.NativeMeasuredQueryTerminal


