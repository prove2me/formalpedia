-- Prove2me | Definitions.hex_dd.hex_75.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSeed
-- name    : DynApproxIdx_Main_NativeGoodEmptyLiveSeed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T07:57:14.345156+00:00
-- url     : https://prove2.me/theorems/dd7509f7-62d1-5378-bf78-3060670a7ce4
-- title:
--   Constructing the empty good-mode raw edit image
-- statement:
--   Given a fixed-scale state with an empty parse root and an empty text header, install an empty raw dictionary and fallback register frame. The resulting state is ready for the good edit ingress on the first insertion.
-- source:
--   A setup lemma for the fixed-scale dynamic approximate text index handler.

import Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress

namespace DynApproxIdx.Main.NativeGoodEmptyLiveSeed
open RangeTree.RAM
open FixedScaleController (header directory)
open NativeGoodEditIngress (GoodLive)
open NativeRejectedLive (Live)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (pattern snapshot scratch config width middle descriptor)
open NativeLetterIngress (rootAt highAt)
open NativePatchRelay (widthPlane)
open NativeNumericFormation (wordsAt)
open OrderedNameTable (Table orderOps)
open NumericParsePass (models spells)
open SignatureArena (encode optCount)
open MeasuredSequence (Sound)

/-- Install an empty raw-text dictionary frame over the ordinary initialized parse directory.
The empty vocabulary and empty occurrence tree need no heap nodes; the three pointers and the
fallback register frame are the only new words. -/
def seed (U inv B top : ℕ) (s : NatState) : NatState :=
  NatState.put (NatState.put
    (NatState.put
      (NatState.put
        (NatState.put
          (NatState.put
            (NatState.put
              (NatState.put
                (NatState.put
                  (NatState.put (NatState.put s 136 top) 137 0) 138 B)
                141 (pattern U inv))
              142 (snapshot U inv))
            143 (scratch U inv))
          144 (s.mem directory))
        145 inv)
      146 (width U))
    147 (middle U)) 148 (descriptor U)

/-- The first insertion can enter the normal good edit ingress from the empty initialized text.
The setup uses an empty vocabulary and occurrence tree, with the fixed-scale directory's empty
root supplying the fallback root pointer. -/
def Spec : Prop :=
  ∀ (R U inv B top : ℕ) (s : NatState),
    256 ≤ U → descriptor U + 6 ≤ inv → scratch U inv + 28 < R →
    160 < top → 3 ≤ B → 8 ≤ U → 2 < R → inv + 2 < R →
    s.mem directory = 0 → s.mem (header + 3) = 0 → s.mem (header + 7) = U →
    s.mem flagCell = 0 →
    GoodLive R U inv B top (none : Table) [] none [] (seed U inv B top s)

end DynApproxIdx.Main.NativeGoodEmptyLiveSeed


