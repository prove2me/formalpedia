-- Prove2me | solution 1 for FunctorialResolution.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:36:46.826277+00:00
-- url     : https://prove2.me/submissions/0e97d7a5-ac0c-4c63-acd7-30373d70e666

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_97.hex_40.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversalLift
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Theorems.hex_63.hex_5a.Thm_FunctorialResolution_Blowup_exists_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor
import Theorems.hex_df.hex_b3.Thm_FunctorialResolution_Blowup_affineBlowup_hom_ext
import Theorems.hex_03.hex_0c.Thm_FunctorialResolution_Blowup_isLocallyGeneratedByNonZeroDivisor_comap_toSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
namespace FunctorialResolution.Blowup
theorem _root_.solution {R : Type u} [CommRing R] (I : Ideal R) :
    IsBlowupAlongIdealSheaf (AffineBlowup.toSpec I) (specIdealSheaf I) := by
  refine And.intro (isLocallyGeneratedByNonZeroDivisor_comap_toSpec I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := exists_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine affineBlowup_hom_ext h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg
end FunctorialResolution.Blowup
