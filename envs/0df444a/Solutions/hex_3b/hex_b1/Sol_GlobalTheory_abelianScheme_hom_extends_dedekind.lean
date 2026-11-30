-- Prove2me | solution 1 for GlobalTheory.abelianScheme_hom_extends_dedekind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:01.275382+00:00
-- url     : https://prove2.me/submissions/d0aff9dc-ef3d-4360-b83a-279e91762aee

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_DedekindExt_exists_of_stalks
import Theorems.hex_7c.hex_79.Thm_GlobalTheory_DedekindExt_exists_fromSpecStalk_factor
import Theorems.hex_e3.hex_5e.Thm_GlobalTheory_DedekindExt_exists_agree_of_extend
import Theorems.hex_bb.hex_77.Thm_GlobalTheory_ExtUnique_isMonHom_of_pullback
import Theorems.hex_74.hex_c3.Thm_GlobalTheory_ExtUnique_pullback_map_injective
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ExtUnique_spec_fractionRing
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory
open DedekindExt
namespace GlobalTheory
theorem _root_.solution :
    (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (G G' : Over (Sp R)) [GrpObj G] [GrpObj G'], IsAbelianScheme G → IsAbelianScheme G' → ∀ f : (Over.pullback (spMap (algebraMap R K))).obj G ⟶ (Over.pullback (spMap (algebraMap R K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap R K))).map F = f := by
  intro H R K _ _ _ _ _ G G' _ _ hG hG' f hf
  obtain ⟨_, _⟩ := ExtUnique.spec_fractionRing R K
  have := hG.smooth
  have := hG'.proper
  have : IsPreimmersion (spMap (algebraMap R K)) := .of_isLocalization (nonZeroDivisors R)
  have : Flat (spMap (algebraMap R K)) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat K (nonZeroDivisors R))
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have hw : f.left ≫ pullback.snd G'.hom _ = pullback.snd G.hom _ := Over.w f
  have hf₀ : (f.left ≫ pullback.fst G'.hom _) ≫ G'.hom = pullback.fst G.hom _ ≫ G.hom := by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition, pullback.condition, ← hw]
    exact (Category.assoc _ _ _).symm
  obtain ⟨F, hF, hF'⟩ := exists_of_stalks G.hom G'.hom (IsPullback.of_hasPullback G.hom (spMap (algebraMap R K)))
    hf₀ fun s : PrimeSpectrum R => by
      by_cases hs : s.asIdeal = ⊥
      · obtain ⟨a, ha⟩ := exists_fromSpecStalk_factor R K (nonZeroDivisors R) s fun r hr hr' =>
          nonZeroDivisors.ne_zero hr (by simpa [hs] using hr')
        refine ⟨_, _, a, _, ha, hf₀, fun Z u u' e => ?_⟩
        rw [(cancel_mono _).1 e]
      · let T := Localization.AtPrime s.asIdeal
        have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hs T
        letI : Algebra T K := IsLocalization.localizationAlgebraOfSubmonoidLe T K s.asIdeal.primeCompl
          (nonZeroDivisors R) s.asIdeal.primeCompl_le_nonZeroDivisors
        have : IsScalarTower R T K := IsLocalization.localization_isScalarTower_of_submonoid_le T K _ _ _
        have : IsFractionRing T K :=
          IsFractionRing.isFractionRing_of_isDomain_of_isLocalization s.asIdeal.primeCompl T K
        have : IsPreimmersion (spMap (algebraMap R T)) := .of_isLocalization s.asIdeal.primeCompl
        obtain ⟨a, ha⟩ := exists_fromSpecStalk_factor R T s.asIdeal.primeCompl s le_rfl
        have hj : spMap (algebraMap T K) ≫ spMap (algebraMap R T) = spMap (algebraMap R K) := by
          rw [← Spec.map_comp, IsScalarTower.algebraMap_eq R T K]; rfl
        obtain ⟨g, hg, hA⟩ := exists_agree_of_extend hj G G' f fun f' hf' => by
          obtain ⟨F, hF, -⟩ := H T K _ _
            (isSemiAbelian_of_isAbelianScheme _ (isAbelianScheme_pullback_obj _ G hG))
            (isSemiAbelian_of_isAbelianScheme _ (isAbelianScheme_pullback_obj _ G' hG')) f' hf'
          exact ⟨F, hF.2⟩
        exact ⟨_, _, a, g, ha, hg, hA⟩
  have e : (Over.pullback (spMap (algebraMap R K))).map (Over.homMk F hF : G ⟶ G') = f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (ExtUnique.pullback_map_left_fst _ _).trans hF'
    · exact (Over.w _).trans (Over.w _).symm
  refine ⟨Over.homMk F hF, ⟨ExtUnique.isMonHom_of_pullback _ _ (e ▸ hf), e⟩, fun F' hF'' => ?_⟩
  exact ExtUnique.pullback_map_injective _ G G' (hF''.2.trans e.symm)
end GlobalTheory
