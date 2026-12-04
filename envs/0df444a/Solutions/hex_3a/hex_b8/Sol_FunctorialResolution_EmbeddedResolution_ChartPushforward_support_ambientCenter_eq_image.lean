-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.ChartPushforward.support_ambientCenter_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:53:58.866182+00:00
-- url     : https://prove2.me/submissions/a7586833-2aa4-4362-ae48-fdf8903ade16

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_21.hex_80.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_StrictTransformClosedImmersion
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_7e.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrictTransformTower
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_e6.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
import Theorems.hex_71.hex_93.Thm_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_eq_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
namespace ChartPushforward
section
variable {S S' : EmbeddedBlowupSequence k Y pY}
end
section
variable (S S' : EmbeddedBlowupSequence k Y pY) (f : S.ambient ⟶ S'.ambient)
  [AlgebraicGeometry.IsClosedImmersion f]
end
section
variable {S S' : EmbeddedBlowupSequence k Y pY}
private theorem range_subset_range_of_ker_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx
private theorem support_ker_eq_range {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have hker : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (range_subset_range_of_ker_le _ h (le_of_eq hker.symm))
    (range_subset_range_of_ker_le h _ (le_of_eq hker))
end
end ChartPushforward
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
open FunctorialResolution.EmbeddedResolution.ChartPushforward
variable {S S' : EmbeddedBlowupSequence k Y pY}
namespace FunctorialResolution.EmbeddedResolution.ChartPushforward
theorem _root_.solution (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.length) :
    ((S'.ambientCenter i).support : Set ↥(S'.schemeAt i)) =
      ⇑(P.levelMap i hi.le) '' ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) := by
  have hJ := P.ambientCenter_eq i hi
  rw [imageIdealSheaf_eq_ker] at hJ
  have hI : ((S.ambientCenter i).support : Set ↥(S.schemeAt i))
      = Set.range ⇑((S.ambientCenter i).subschemeι) := by
    have h2 := support_ker_eq_range ((S.ambientCenter i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.ambientCenter i).subschemeι ≫ P.levelMap i hi.le)
      = ⇑(P.levelMap i hi.le) ∘ ⇑((S.ambientCenter i).subschemeι) := rfl
  rw [hJ, support_ker_eq_range, hI, hcomp, Set.range_comp]
end FunctorialResolution.EmbeddedResolution.ChartPushforward
