-- Prove2me | Definitions.hex_a2.hex_4e.Def_DynApproxIdx_Main_NativeGoodLiveFromFallbackImage
-- name    : DynApproxIdx_Main_NativeGoodLiveFromFallbackImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T02:24:20.613818+00:00
-- url     : https://prove2.me/theorems/a24ebb27-45c9-5cff-af90-b17bc024239a
-- title:
--   Recover a good-edit live image from the fallback image
-- statement:
--   If a memory has the raw fallback live-text invariant and agrees with a good-mode state after the sticky flag is raised, then raising that flag reconstructs the exact GoodLive input required by good-edit ingress.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress

namespace DynApproxIdx.Main.NativeGoodLiveFromFallbackImage
open RangeTree.RAM OrderedNameTable
open FixedScaleController (header)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (FallbackAt)
open NativeRejectedLive (Live)
open NativeGoodEditIngress (GoodLive)

/-- A fallback image whose flag cell is temporarily lowered is a valid starting image for the
accepted good-edit ingress: raising the flag recovers the raw live-text invariant. -/
def Spec : Prop :=
  ∀ (w sc M X E N C n : ℕ) (T : List ℕ) (m : ℕ → BitVec w) (s : NatState),
    FallbackAt sc M X E N C n T m →
    s.mem flagCell = 0 →
    (∀ j, 128 ≤ j → j ≠ header+2 →
      (s.put flagCell 1).mem j = (m j).toNat) →
    ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
      GoodLive (cap sc) U inv B top t L old T s

end DynApproxIdx.Main.NativeGoodLiveFromFallbackImage


