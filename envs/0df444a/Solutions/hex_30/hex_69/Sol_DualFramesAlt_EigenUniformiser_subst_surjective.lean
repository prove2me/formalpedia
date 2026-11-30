-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.subst_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:58.887912+00:00
-- url     : https://prove2.me/submissions/e454044a-42eb-448f-be6d-0a22868894cc

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Theorems.hex_ec.hex_a8.Thm_DualFramesAlt_EigenUniformiser_subst_subst_substInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (f : PowerSeries O) : ∃ g : PowerSeries O, f = PowerSeries.subst p g :=
  ⟨PowerSeries.subst (substInvOfIsUnit p hp1) f, (subst_subst_substInv hp0 hp1 f).symm⟩
end DualFramesAlt.EigenUniformiser
