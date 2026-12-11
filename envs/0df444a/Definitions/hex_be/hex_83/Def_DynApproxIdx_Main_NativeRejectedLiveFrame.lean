-- Prove2me | Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
-- name    : DynApproxIdx_Main_NativeRejectedLiveFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:15:11.592765+00:00
-- url     : https://prove2.me/theorems/be8304e0-b0e3-5758-8d27-9e956a3682da
-- title:
--   The live raw text is confined below the pattern window
-- statement:
--   The live raw text of the fallback mode only reads heap cells below the pattern window and other than the operation counter, so any state that agrees with it there holds the same live raw text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive

namespace DynApproxIdx.Main.NativeRejectedLiveFrame
open RangeTree.RAM OrderedNameTable
open FixedScaleController (header)
open NativeRejectedLive (Live)

/-- The live raw text only reads the heap below the pattern window `inv+U`, apart from the
operation counter at `header+2`. Writes elsewhere preserve it. -/
def Spec : Prop :=
  ∀ (R U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table) (T : List ℕ) (s d : NatState),
    Live R U inv B top t L old T s → top ≤ inv →
    (∀j,128 ≤ j → j < inv+U → j≠header+2 → d.mem j=s.mem j) →
    Live R U inv B top t L old T d
end DynApproxIdx.Main.NativeRejectedLiveFrame


