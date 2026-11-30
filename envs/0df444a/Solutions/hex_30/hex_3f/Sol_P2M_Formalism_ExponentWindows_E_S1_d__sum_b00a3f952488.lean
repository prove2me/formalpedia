-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_S1_d__sum_b00a3f952488
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:01:28.546383+00:00
-- url     : https://prove2.me/submissions/5d6830ca-d40e-4b03-97dd-0852709ee9a4

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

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
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → ZMod n → V) :
    L.dφ (∑ c ∈ s, f c) = ∑ c ∈ s, L.dφ (f c) := by
  funext i
  simp only [Lat.dφ, Finset.sum_apply, map_sum, Finset.sum_sub_distrib]
end Formalism.ExponentWindows.E.S1
