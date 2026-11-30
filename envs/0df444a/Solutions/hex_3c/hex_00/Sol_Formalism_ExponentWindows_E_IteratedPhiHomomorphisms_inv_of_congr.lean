-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.inv_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:35:53.405674+00:00
-- url     : https://prove2.me/submissions/99c952b1-bbd1-409c-9f42-f3e69a23ff9c

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (γ : V →+ V) (U : Submodule (PowerSeries O) V) (hU : ∀ u ∈ U, γ u ∈ U)
    (a : PowerSeries O) (ha : ∀ v, γ (a • v) = a • γ v) {v w : V} (hw : γ w - w ∈ U)
    (hv : v - a • w ∈ U) : γ v - v ∈ U := by
  have e : γ v - v = (γ (v - a • w) - (v - a • w)) + a • (γ w - w) := by
    rw [map_sub, ha, smul_sub]; abel
  rw [e]
  exact U.add_mem (U.sub_mem (hU _ hv) hv) (U.smul_mem _ hw)
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
