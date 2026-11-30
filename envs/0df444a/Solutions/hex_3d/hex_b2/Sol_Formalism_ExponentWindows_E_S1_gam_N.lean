-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:29.656166+00:00
-- url     : https://prove2.me/submissions/9d5bd747-2ce1-49bc-a456-c28e0e24325a

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_a2.hex_cb.Thm_Formalism_ExponentWindows_E_S1_sm_le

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
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) (i : ZMod n) {v : V}
    (hv : v ∈ L.N i) : L.γ i v ∈ L.N i := by
  have := (L.N i).add_mem (sm_le _ _ (h1 i v hv)) hv
  simpa using this
end Formalism.ExponentWindows.E.S1
