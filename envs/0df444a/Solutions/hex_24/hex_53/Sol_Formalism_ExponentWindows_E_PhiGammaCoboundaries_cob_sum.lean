-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PhiGammaCoboundaries.cob_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:22:49.159242+00:00
-- url     : https://prove2.me/submissions/0c43641d-3c1c-4364-883a-351a3ae46194

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
import Theorems.hex_2f.hex_0e.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_cob_zero
import Theorems.hex_fa.hex_10.Thm_Formalism_ExponentWindows_E_PhiGammaCoboundaries_cob_add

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
open Formalism.ExponentWindows.E.PhiGammaCoboundaries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.PhiGammaCoboundaries
theorem _root_.solution (L : Lat B n V) {ι : Type} (s : Finset ι) (y z : ι → ZMod n → V)
    (h : ∀ c ∈ s, L.IsCobound (y c) (z c)) :
    L.IsCobound (∑ c ∈ s, y c) (∑ c ∈ s, z c) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using cob_zero L) ?_
  intro c s hc ih h
  rw [Finset.sum_insert hc, Finset.sum_insert hc]
  exact cob_add L (h c (Finset.mem_insert_self c s))
    (ih fun c' hc' => h c' (Finset.mem_insert_of_mem hc'))
end Formalism.ExponentWindows.E.PhiGammaCoboundaries
