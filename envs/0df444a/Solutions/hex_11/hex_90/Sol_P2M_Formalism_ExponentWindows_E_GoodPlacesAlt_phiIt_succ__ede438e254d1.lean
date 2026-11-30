-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:48.304125+00:00
-- url     : https://prove2.me/submissions/f1002663-2c8a-43b8-a1df-0ed4e7c9ad7c

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (i : ZMod n) (k : ℕ) (v : V) :
    L.phiIt i (k + 1) v = L.phiIt (i + 1) k (L.φ (i + 1) v) := by
  induction k with
  | zero => simp [Lat.phiIt]
  | succ k ih =>
    have e : i + ((k + 1 + 1 : ℕ) : ZMod n) = i + 1 + ((k + 1 : ℕ) : ZMod n) := by
      push_cast
      ring
    calc L.phiIt i (k + 1 + 1) v = L.φ (i + ((k + 1 + 1 : ℕ) : ZMod n)) (L.phiIt i (k + 1) v) := rfl
      _ = L.φ (i + 1 + ((k + 1 : ℕ) : ZMod n)) (L.phiIt (i + 1) k (L.φ (i + 1) v)) := by
        rw [e, ih]
      _ = L.phiIt (i + 1) (k + 1) (L.φ (i + 1) v) := rfl
end Formalism.ExponentWindows.E.GoodPlacesAlt
