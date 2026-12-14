-- Prove2me | Definitions.hex_d6.hex_74.Def_DynApproxIdx_Main_NativeMeasuredQueryPublication
-- name    : DynApproxIdx_Main_NativeMeasuredQueryPublication
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:44:04.097264+00:00
-- url     : https://prove2.me/theorems/d674aa1d-d6d0-551b-9df5-efbb62b4422b
-- title:
--   A sampled query layer supplies the next measured row
-- statement:
--   A scoped query layer run with its actual sampled bits and vocabulary produces the measured row for the next parse pass. The result uses a common duplicate-free vocabulary extending the current one. It requires the five published directory words and the child pointers and summary cells of each measured node to remain available.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_f4.hex_c5.Def_DynApproxIdx_Main_NativeMeasuredQueryDirectory
import Definitions.hex_16.hex_fd.Def_DynApproxIdx_Main_NativeScopedQueryDirectoryStep
import Definitions.hex_27.hex_e6.Def_DynApproxIdx_Main_NativeFaithfulRow

namespace DynApproxIdx.Main.NativeMeasuredQueryPublication
open DynBrooks RangeTree.RAM
open NativeFramedQueryDirectoryStep (Layer LayerResult)
open NativeScopedQueryDirectoryStep (LayerReady)
open NativeRunFramedQueryLayer (sample)
open NativeRunAndPublishQueryLayer (turn)
open NativeMaterializeLayerSide (updates)
open NativeNumericFormation (Pass)
open NumericParsePass (pack)
open NativeFaithfulExtend (vocName vocDec)
open NativeMeasuredQueryDirectory (QueryRow Retained)
open FixedScaleQueryArena (frame directory arena)
open SignatureArena (observe)

def flags {w : ℕ} (q : Layer) (mode : Pass) (η : ℕ → BitVec w) (c : Config w) :=
  let ids:=(pack q.table (q.rows mode)).1
  let trace:=updates (sample mode) q.planes q.permanent q.temporary η ids c.coinPos
  NativeMaterializeLayerSide.side (sample mode) q.permanent trace

/-- The selected cache bit of a name defines the next half-pass partition on
the final joint vocabulary. A half pass is always followed by a run pass. -/
def nextPass (mode : Pass) (V : List ParseSymbol) (f : ℕ → Bool) : FragmentPass :=
  match mode with
  | .runs => .half (V.filter (fun x=>f (vocName V x))).toFinset
  | .pairs => .runs

def Spec : Prop :=
  ∀ (σ w U H B depth N j : ℕ) (q : Layer) (mode : Pass) (η : ℕ→BitVec w)
    (c d : Config w) (names nodes root : ℕ) (done : Finset ℕ) (L' V : List ParseSymbol)
    (s : NatState),
    LayerReady σ (frame U H) N q mode η c →
    LayerResult q (frame U H) N mode η c d names nodes root done L' →
    q.arena=arena (cap σ) B U H depth (turn mode) →
    q.next.D=directory U H → q.next.row=j →
    (d.mem 6).toNat ≤ q.arena.limit →
    L' <+: V → V.Nodup →
    (∀i : Fin 5,s.mem (FixedScaleController.rowAddress (directory U H) j+i)=
      (observe d).mem (FixedScaleController.rowAddress (directory U H) j+i)) →
    Retained q.arena done (observe d) s →
    QueryRow (cap σ) U H j (nextPass mode V (flags q mode η c)) (vocName V) (vocDec V)
      (NativeInternedParsePass.symbols mode q.sideSet q.input) s
end DynApproxIdx.Main.NativeMeasuredQueryPublication


