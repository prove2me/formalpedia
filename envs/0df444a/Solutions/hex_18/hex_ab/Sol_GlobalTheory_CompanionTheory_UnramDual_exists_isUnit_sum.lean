-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.exists_isUnit_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:36.479257+00:00
-- url     : https://prove2.me/submissions/d82f6692-5da2-4350-9ac1-c6bed8129ac1

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
import Theorems.hex_f3.hex_9a.Thm_GlobalTheory_CompanionTheory_UnramDual_res_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
variable {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution [Nonempty ι] (e : ι → A ≃+* A)
    (hd : ∀ i j, i ≠ j → ∃ x, IsUnit (e i x - e j x)) : ∃ x, IsUnit (∑ i, e i x) := by
  by_contra hne
  push_neg at hne
  have h := res_indep e hd (fun _ => 1) (fun x => by
    have : residue A (∑ i, e i x) = 0 := by
      rw [residue_eq_zero_iff]; exact hne x
    simpa [map_sum] using this)
  exact one_ne_zero (congrFun h (Classical.arbitrary ι))
end GlobalTheory.CompanionTheory.UnramDual
