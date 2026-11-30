-- Prove2me | solution 1 for GlobalTheory.ConstLift.exists_constLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:52:36.542974+00:00
-- url     : https://prove2.me/submissions/59aa650e-b3d3-43e4-a697-0aaad181455d

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ee.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeformationComplex
import Theorems.hex_95.hex_70.Thm_GlobalTheory_ConstLift_isGrpPullback_of_eq_id
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstLift
namespace GlobalTheory.ConstLift
theorem _root_.solution : ∀ (A₀ : Over (Sp ℂ)) [GrpObj A₀] (g : ℕ), IsAbelianScheme A₀ →
    SmoothOfRelativeDimension g A₀.hom → ∀ (D : Type) [CommRing D] [Algebra ℂ D] (π : D →+* ℂ),
    (∀ a : ℂ, π (algebraMap ℂ D a) = a) →
    ∃ (A' : Over (Sp D)) (_ : GrpObj A') (q : A'.left ⟶ A₀.left) (i : A₀.left ⟶ A'.left),
      IsAbelianScheme A' ∧ SmoothOfRelativeDimension g A'.hom ∧ IsGrpPullback A' A₀ (spMap (algebraMap ℂ D)) q ∧
        IsGrpPullback A₀ A' (spMap π) i ∧ i ≫ q = 𝟙 _ := by
  intro A₀ _ g h hg D _ _ π hπ
  have e : spMap π ≫ spMap (algebraMap ℂ D) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show π.comp (algebraMap ℂ D) = RingHom.id ℂ from RingHom.ext hπ,
      CommRingCat.ofHom_id, Spec.map_id]
  have w : 𝟙 A₀.left ≫ A₀.hom = (A₀.hom ≫ spMap π) ≫ spMap (algebraMap ℂ D) := by
    rw [Category.assoc, e, Category.id_comp, Category.comp_id]
  have hq := isGrpPullback_pullback A₀ (spMap (algebraMap ℂ D))
  refine ⟨(Over.pullback (spMap (algebraMap ℂ D))).obj A₀, inferInstance,
    pullback.fst A₀.hom (spMap (algebraMap ℂ D)), pullback.lift _ _ w, ?_, ?_, hq, ?_, pullback.lift_fst _ _ w⟩
  · exact
      { comm := by have := h.comm; infer_instance
        smooth := by have := h.smooth; change Smooth (pullback.snd A₀.hom _); infer_instance
        proper := by have := h.proper; change IsProper (pullback.snd A₀.hom _); infer_instance
        geomConnected := by
          have := h.geomConnected; change GeometricallyConnected (pullback.snd A₀.hom _); infer_instance }
  · change SmoothOfRelativeDimension g (pullback.snd A₀.hom _)
    exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback
      (IsPullback.of_hasPullback A₀.hom _) hg
  · exact hq.cancel (isGrpPullback_of_eq_id A₀ e (pullback.lift_fst _ _ w)) (pullback.lift_snd _ _ w)
end GlobalTheory.ConstLift
