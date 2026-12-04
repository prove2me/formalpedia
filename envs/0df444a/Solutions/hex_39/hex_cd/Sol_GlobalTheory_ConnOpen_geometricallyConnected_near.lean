-- Prove2me | solution 1 for GlobalTheory.ConnOpen.geometricallyConnected_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:38:53.063892+00:00
-- url     : https://prove2.me/submissions/a3b26bfe-2638-4499-85ff-817567fea89a

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeometricallyConnectedOpenConditionSmoothProject
import Theorems.hex_c3.hex_e4.Thm_GlobalTheory_ConnOpen_surjective_appTop
import Theorems.hex_95.hex_40.Thm_GlobalTheory_ConnOpen_triv_pull
import Theorems.hex_86.hex_f2.Thm_GlobalTheory_ConnOpen_preconnectedSpace_of_line
import Theorems.hex_7f.hex_ba.Thm_GlobalTheory_ConnOpen_exists_nonempty_fibre
import Theorems.hex_14.hex_e2.Thm_GlobalTheory_AbLaw_Seesaw_exists_kernel_vector
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_AbLaw_Seesaw_exists_mem
import Theorems.hex_c4.hex_99.Thm_GlobalTheory_AbLaw_Seesaw_loc_of_triv
import Theorems.hex_16.hex_d6.Thm_GlobalTheory_AbLaw_Seesaw_loc_smul
import Theorems.hex_e2.hex_17.Thm_GlobalTheory_AbLaw_Seesaw_mem_of_isUnit
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_AbLaw_isProper_of_isProjBy
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_ProjSpace_isProjBy_iff_isProjOver
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_T_nonempty_perfectSectionsComplex_of_smooth_proj
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConnOpen
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Seesaw ReciprocityTheory.ChartRestriction.G.Out
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ConnOpen
theorem _root_.solution : ∀ (R : Type) [CommRing R] (Z : Scheme.{0}) (s : Z ⟶ Sp R) (K : Type) [Field K] (x : R →+* K), IsProjOver s → Smooth s → GeometricallyConnected (pullback.snd s (spMap x)) → ∃ f : R, x f ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ f) → GeometricallyConnected (pullback.snd s (spMap φ)) := by
  intro R _ Z s K _ x hp hs hc
  have hp' := (GlobalTheory.ProjSpace.isProjBy_iff_isProjOver s).2 hp
  obtain ⟨P⟩ := GlobalTheory.T.nonempty_perfectSectionsComplex_of_smooth_proj R Z s hs hp' _ (Inh.trivLB_isLB _)
  have hpr : IsProper s := GlobalTheory.AbLaw.isProper_of_isProjBy R Z s hp'
  let L := AlgebraicClosure K
  let g₀ : R →+* L := (algebraMap K L).comp x
  let q := pullback.snd s (spMap x)
  let y₀ : Sp L ⟶ Sp K := spMap (algebraMap K L)
  have h₀ : IsPullback (pullback.fst q y₀ ≫ pullback.fst s (spMap x)) (pullback.snd q y₀) s
      (Spec.map (CommRingCat.ofHom g₀)) := by
    have := (IsPullback.of_hasPullback q y₀).paste_horiz (IsPullback.of_hasPullback s (spMap x))
    rwa [← Spec.map_comp] at this
  have hi := GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ q inferInstance hc
  have hint : IsIntegral (pullback q y₀) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback q y₀)
  have hpr₀ : IsProper (pullback.snd q y₀) := MorphismProperty.of_isPullback h₀ hpr
  obtain ⟨v, -, hu, hline⟩ := loc_of_triv P h₀ (Inh.trivLB_isLB _) (triv_pull _)
  obtain ⟨x₀⟩ : Nonempty ↥(pullback q y₀) := inferInstance
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_mem P ((pullback.fst q y₀ ≫ pullback.fst s (spMap x)) x₀)
    have h₁ := mem_of_isUnit (hu i) (y := x₀) hi
    rw [← zero_smul L (0 : Fin P.a → L), loc_smul, map_zero, zero_mul, Scheme.basicOpen_zero] at h₁
    exact h₁
  obtain ⟨δ, v₀, hδ, hker⟩ := exists_kernel_vector g₀ P.D₀ v hv0 (hline (surjective_appTop _))
  obtain ⟨e, he, him⟩ := exists_nonempty_fibre s s.isOpenMap g₀ h₀.w x₀
  refine ⟨δ * e, fun h0 => mul_ne_zero hδ he ?_, fun R' _ φ hφ => ?_⟩
  · rw [← map_mul]
    exact (congrArg (algebraMap K L) h0).trans (map_zero _)
  refine ⟨geometrically_iff_of_commRing.2 fun F _ _ Y fst snd h => ?_⟩
  let g : R →+* F := (algebraMap R' F).comp φ
  have h₁ : IsPullback (fst ≫ pullback.fst s (spMap φ)) snd s (Spec.map (CommRingCat.ofHom g)) := by
    have := h.paste_horiz (IsPullback.of_hasPullback s (spMap φ))
    rwa [← Spec.map_comp] at this
  have hg : IsUnit (g δ * g e) := by
    rw [← map_mul]
    exact hφ.map (algebraMap R' F)
  have := preconnectedSpace_of_line P h₁ _ (hker F g (isUnit_of_mul_isUnit_left hg))
  obtain ⟨y, hy⟩ := him (PrimeSpectrum.comap g ⊥) fun hm =>
    (isUnit_of_mul_isUnit_right hg).ne_zero hm
  obtain ⟨z, -⟩ := Scheme.exists_preimage_of_isPullback h₁ y (⊥ : PrimeSpectrum F) hy
  exact ⟨⟨z⟩⟩
end GlobalTheory.ConnOpen
