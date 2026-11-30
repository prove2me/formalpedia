-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.coefficientDependence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:09:59.02278+00:00
-- url     : https://prove2.me/submissions/e52c7ed6-d46e-45a3-9cd3-7e4179500c6b

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_2d.hex_0f.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_coeff_divisible
import Theorems.hex_96.hex_f7.Thm_Formalism_MainNotions_LemmaBAlt_lift_region_plane_invariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) : CoefficientDependence D := by
  unfold CoefficientDependence
  intro p f _ O _ _ _ _ S _ _ r K ι LL g g' hg hg'
  exact ⟨fun h F => ⟨lift_region_plane_invariant p f O S LL r g g' hg hg' h F, lift_region_plane_invariant p f O S LL r g' g hg' hg h.symm F⟩,
    fun F hF m => lift_substitution_coeff_divisible p f O S.w LL r g hg F hF m⟩
end Formalism.MainNotions.LemmaBAlt
