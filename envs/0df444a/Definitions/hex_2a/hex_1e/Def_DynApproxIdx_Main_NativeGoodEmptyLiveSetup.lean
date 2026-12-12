-- Prove2me | Definitions.hex_2a.hex_1e.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSetup
-- name    : DynApproxIdx_Main_NativeGoodEmptyLiveSetup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:17:00.786105+00:00
-- url     : https://prove2.me/theorems/2a1ecbf3-80ba-5831-9c33-35c86d10be7d
-- title:
--   Materialize the empty raw edit state for first insertion
-- statement:
--   From the initialized empty fixed-scale directory, install the literal raw-fallback registers and empty dictionary state needed by the normal edit ingress. The resulting memory is a GoodLive state and the setup takes eleven RAM stores.
-- source:
--   Dynamic Approximate Text Indexing, empty-text initialization and edit ingress construction.

import Definitions.hex_dd.hex_75.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSeed

namespace DynApproxIdx.Main.NativeGoodEmptyLiveSetup
open RangeTree.RAM
open NativeGoodEmptyLiveSeed
open NativeGoodEditIngress (GoodLive)
open NativeEnterRejectedMode
open NativeLetterIngress (rootAt highAt)
open NativeRejectedLive (Live)
open FixedScaleController (header directory)
open NativeRejectedHardQuery (flagCell)
open OrderedNameTable (Table)

/-- The literal writes for the empty raw dictionary and its fallback registers. -/
def writes (U inv B top : ℕ) : List (ℕ × ℕ) :=
  [(136,top),(137,0),(138,B),(141,NativeEnterRejectedMode.pattern U inv),
    (142,NativeEnterRejectedMode.snapshot U inv),(143,NativeEnterRejectedMode.scratch U inv),
    (144,0),(145,inv),(146,NativeEnterRejectedMode.width U),
    (147,NativeEnterRejectedMode.middle U),(148,NativeEnterRejectedMode.descriptor U)]

def storeSeq : List (ℕ × ℕ) → Cmd
  | [] => .skip
  | (a,v)::ws => .seq (.store (.lit a) (.lit v)) (storeSeq ws)

def applyWrites : List (ℕ × ℕ) → NatState → NatState
  | [], s => s
  | (a,v)::ws, s => applyWrites ws (s.put a v)

def program (U inv B top : ℕ) : Cmd := storeSeq (writes U inv B top)

/-- The initial stores materialize the empty raw state used by the normal edit ingress. -/
def Spec : Prop :=
  ∀ (R U inv B top : ℕ) (s : NatState),
    256 ≤ U → NativeEnterRejectedMode.descriptor U + 6 ≤ inv →
    NativeEnterRejectedMode.scratch U inv + 28 < R →
    160 < top → top < R → 3 ≤ B → B < R → 8 ≤ U → 2 < R → inv + 2 < R →
    s.mem directory = 0 → s.mem (header + 3) = 0 → s.mem (header + 7) = U → s.mem flagCell = 0 →
    BEval R (program U inv B top) s 11 (NativeGoodEmptyLiveSeed.seed U inv B top s) ∧
    GoodLive R U inv B top (none : Table) [] none []
      (NativeGoodEmptyLiveSeed.seed U inv B top s)

end DynApproxIdx.Main.NativeGoodEmptyLiveSetup


