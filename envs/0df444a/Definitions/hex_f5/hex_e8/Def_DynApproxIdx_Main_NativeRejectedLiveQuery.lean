-- Prove2me | Definitions.hex_f5.hex_e8.Def_DynApproxIdx_Main_NativeRejectedLiveQuery
-- name    : DynApproxIdx_Main_NativeRejectedLiveQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:16:16.912637+00:00
-- url     : https://prove2.me/theorems/f5e81378-1b4b-5fcf-a418-4edd5d758944
-- title:
--   Readiness of a fallback query on the live raw text
-- statement:
--   On the live raw text of the fallback mode, a residual query with its words delivered and the dispatcher registers set meets the input of the rejected hard query, using the shared configuration frame and the pattern, snapshot and scratch windows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_8b.hex_54.Def_DynApproxIdx_Main_NativeRejectedFixedScaleOperation

namespace DynApproxIdx.Main.NativeRejectedLiveQuery
open RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (commitCell)
open NativeEnterRejectedMode (pattern snapshot scratch)
open NativeRejectedLive (Live)

/-- On the live raw text, a residual query whose words are delivered meets the input of the
rejected hard query, with the fallback frame at the shared configuration base. -/
def Spec : Prop :=
  ∀ (σ U inv B top k count : ℕ) (t : Table) (L : List ParseSymbol) (old : Table) (P T : List ℕ) (κ : QKind)
    (s u : NatState),
    Live (cap σ) U inv B top t L old T s → top ≤ inv →
    P.length < U → T.length < U → k < cap σ → NativeApproximatePath.paths (ShortWindow.canEdit κ) k < cap σ →
    (∀j∈P,j < cap σ) → s.mem commitCell=count → count+1 < cap σ →
    u.input=P → u.mem 0=P.length → u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativeRejectedHardQuery.Input σ base B top (s.mem directory) inv (pattern U inv) (snapshot U inv) (scratch U inv)
      k count (old.map encode) L P T κ u
end DynApproxIdx.Main.NativeRejectedLiveQuery


