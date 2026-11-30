-- Prove2me | solution 1 for GlobalTheory.associated_of_associated_at_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:24.412311+00:00
-- url     : https://prove2.me/submissions/1a705183-247c-4ba6-a1fe-5fa1d8a9e953

import Mathlib
import Definitions.hex_ff.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_MemRangeOfForallHeightOne
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizations
import Theorems.hex_f9.hex_61.Thm_GlobalTheory_dvd_of_associated_at_height_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (a b : A),
      a ≠ 0 → b ≠ 0 →
      (∀ (q : Ideal A) [q.IsPrime], q.height = 1 →
        Associated (algebraMap A (Localization.AtPrime q) a)
          (algebraMap A (Localization.AtPrime q) b)) →
      Associated a b := by
  intro A _ _ _ _ a b ha hb h
  refine associated_of_dvd_dvd ?_ ?_
  · exact dvd_of_associated_at_height_one A b a ha (fun q _ h1 => (h q h1).symm)
  · exact dvd_of_associated_at_height_one A a b hb h
end GlobalTheory
