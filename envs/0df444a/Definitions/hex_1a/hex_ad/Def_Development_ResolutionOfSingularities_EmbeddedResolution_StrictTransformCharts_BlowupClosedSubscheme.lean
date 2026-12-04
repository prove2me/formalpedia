-- Prove2me | Definitions.hex_1a.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:06:10.777109+00:00
-- url     : https://prove2.me/theorems/1aad6347-825b-5761-bd19-f16c1989a980
-- title:
--   Blowup Closed Subscheme
-- statement:
--   Definitions and structural lemmas for Blowup Closed Subscheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/BlowupClosedSubscheme.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_7d.hex_37.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProper
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_39.hex_5b.Thm_FunctorialResolution_Blowup_comap_le_strictTransform
import Theorems.hex_ed.hex_20.Thm_FunctorialResolution_EmbeddedResolution_comap_le_strictTransform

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
namespace FunctorialResolution.EmbeddedResolution
theorem ker_le_ker_strictTransform_subschemeι_comp {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((Blowup.strictTransform π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact comap_le_strictTransform π Z j.ker
theorem exists_comp_eq_strictTransform_subschemeι_comp {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (Blowup.strictTransform π Z j.ker).subscheme ⟶ S,
      q ≫ j = (Blowup.strictTransform π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((Blowup.strictTransform π Z j.ker).subschemeι ≫ π)
      (ker_le_ker_strictTransform_subschemeι_comp j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩
def strictTransformLiftOfClosedImmersion {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (Blowup.strictTransform π Z j.ker).subscheme ⟶ S :=
  (exists_comp_eq_strictTransform_subschemeι_comp j π Z).choose
end FunctorialResolution.EmbeddedResolution
end


