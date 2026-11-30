-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.restrictIdeal_strictTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:53.245757+00:00
-- url     : https://prove2.me/submissions/8c08b74f-d098-4695-8c50-4946d9665f8e

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Theorems.hex_c1.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_strictTransform_eq_saturation
import Theorems.hex_5e.hex_bd.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_saturation
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (strictTransformι π Z D)] (V : X₁.Opens) :
    restrictIdeal (Blowup.strictTransform π Z D) V = Blowup.strictTransform (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (saturationι (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (strictTransformι π Z D))
  rw [strictTransform_eq_saturation π Z D, strictTransform_eq_saturation (V.ι ≫ π) Z D,
    restrictIdeal_saturation (Z.comap π) (D.comap π) V, restrictIdeal_eq_comap_ι, restrictIdeal_eq_comap_ι,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
end FunctorialResolution.EmbeddedResolution
