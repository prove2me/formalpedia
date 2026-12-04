-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.bChartEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:58:48.502572+00:00
-- url     : https://prove2.me/submissions/ff3a7ae3-d82d-4ed0-ba4b-5020ca7100d7

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_a5.hex_f4.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalCoordBlowupSubstPushoutOfFlat
import Definitions.hex_bd.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
import Definitions.hex_25.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsAffineOpenImagePullbackOpenImmersionChart
import Definitions.hex_65.hex_46.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdealSheafComapEqSpecIdealSheafOfEqMap
import Definitions.hex_d8.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BChartEx
import Theorems.hex_97.hex_95.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_exists_isPullback_of_flat
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_40.hex_80.Thm_FunctorialResolution_Blowup_isBlowupAlongIdealSheaf_affineBlowup_toSpec
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_14.hex_cc.Thm_UpperTheory_exists_affineBlowup_coordinate_chart_cover
import Theorems.hex_be.hex_10.Thm_UpperTheory_idealSheaf_comap_eq_specIdealSheaf_of_eq_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_isAffineOpen_image_pullback_openImmersion_chart
import Theorems.hex_b1.hex_c0.Thm_UpperTheory_surjective_eval_coordBlowupSubst_pushout_of_flat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.G.BChartEx := by
  intro R _ X W π I hπ N D A _ φ hφ hI
  classical
  set J : Ideal (MvPolynomial (Fin D) A) := coordIdeal A Finset.univ with hJ
  have hIJ : I.ideal N = Ideal.map φ J := by
    rw [show I.ideal N = _ from hI, hJ, coordIdeal_eq_span, Ideal.map_span, Finset.coe_univ,
      Set.image_univ, ← Set.range_comp]
    rfl
  have hcomap := UpperTheory.idealSheaf_comap_eq_specIdealSheaf_of_eq_map I N J φ hIJ
  haveI hfl : Flat ((IsAffineOpen.isoSpec N.2).hom ≫ Spec.map (CommRingCat.ofHom φ)) := by
    have h2 : Flat (Spec.map (CommRingCat.ofHom φ)) := Flat.SpecMap_iff.2 hφ
    exact MorphismProperty.comp_mem @Flat _ _ inferInstance h2
  have hres := hπ.restrict N.1
  rw [hcomap] at hres
  obtain ⟨q, -, hpb⟩ :=
    (isBlowupAlongIdealSheaf_affineBlowup_toSpec J).exists_isPullback_of_flat _ hres
  obtain ⟨c, hc, hcomp, hcov, hint⟩ := UpperTheory.exists_affineBlowup_coordinate_chart_cover A D
  haveI := hc
  have key := fun j => UpperTheory.isAffineOpen_image_pullback_openImmersion_chart (Over.Hom.left π) N.1 N.2 φ (AffineBlowup.toSpec J) q hpb
      (coordBlowupSubst A Finset.univ j).toRingHom (c j) (hcomp j)
  choose haff hle ρ hpush hbo using key
  have hy : ∀ j, (fun k => ρ j (if k = j then 1 else MvPolynomial.X k)) =
      fun k => if k = j then 1 else ρ j (MvPolynomial.X k) := by
    intro j
    funext k
    split_ifs <;> simp
  have alg := fun j => UpperTheory.surjective_eval_coordBlowupSubst_pushout_of_flat φ hφ j (Scheme.Hom.appLE (Over.Hom.left π) N.1 _ (hle j)).hom
    (ρ j) (hpush j)
  refine ⟨{ V := fun j => (Over.Hom.left π ⁻¹ᵁ N.1).ι ''ᵁ q ⁻¹ᵁ (c j).opensRange
            aff := haff
            le := hle
            cov := ?_
            y := fun j k => ρ j (if k = j then 1 else MvPolynomial.X k)
            surj := fun j => ?_
            ker := fun j => ?_
            inter := fun j k => hbo j _ _ (hint j k)
            nzd := fun j => (alg j).2.2 }⟩
  · apply le_antisymm (iSup_le hle)
    intro x hx
    have hmem : q ⟨x, hx⟩ ∈ ⨆ j, (c j).opensRange := by
      rw [hcov]
      trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, ⟨x, hx⟩, hj, rfl⟩
  · rw [hy j]
    exact (alg j).1
  · rw [hy j]
    exact (alg j).2.1
end UpperTheory.Gal.KunnethLefschetz.G
