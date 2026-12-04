-- Prove2me | solution 1 for GlobalTheory.CubeLocal.triv_locally_of_faces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:05:13.128699+00:00
-- url     : https://prove2.me/submissions/cacd6c07-a1b5-4d65-a767-8e7b525fe798

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivPullCompIff
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LineBundleTrivialBasicOpenOfTrivialFibreProductStatement
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BijectiveAppTopBaseChange
import Definitions.hex_1f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeLocallyTwoProjectiveFactors
import Theorems.hex_d6.hex_38.Thm_GlobalTheory_CubeLocal_trivAt_id_iff
import Theorems.hex_03.hex_d0.Thm_GlobalTheory_CubeLocal_exists_pair_chart
import Theorems.hex_10.hex_3a.Thm_GlobalTheory_CubeLocal_exists_triple_chart
import Theorems.hex_62.hex_3b.Thm_P2M_GlobalTheory_CubeLocal_trivAt_face__87f26d2c1f5a
import Theorems.hex_c7.hex_fb.Thm_P2M_GlobalTheory_CubeLocal_trivAt_face__2f129f50afe6
import Theorems.hex_25.hex_46.Thm_P2M_GlobalTheory_CubeLocal_trivAt_face__6eecd989e3ba
import Theorems.hex_8c.hex_6c.Thm_GlobalTheory_CubeLocal_geometricallyConnected_of_integral
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_CubeLocal_exists_section_baseChange
import Theorems.hex_85.hex_b7.Thm_GlobalTheory_CubeLocal_bijective_appTop_baseChange
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f7.hex_28.Thm_GlobalTheory_AbLaw_CubeGen_fibTriv_clopen
import Theorems.hex_b7.hex_79.Thm_GlobalTheory_AbLaw_CubeGen_isOpen_locTriv
import Theorems.hex_2b.hex_57.Thm_GlobalTheory_AbLaw_CubeGen_locTriv_subset
import Theorems.hex_fe.hex_5b.Thm_GlobalTheory_AbLaw_CubeGen_triv_pull_comp_iff
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_AbLaw_isProjBy_baseChange
import Theorems.hex_0b.hex_4e.Thm_GlobalTheory_AbLaw_isProjBy_tensor
import Theorems.hex_4e.hex_60.Thm_GlobalTheory_AbLaw_nonempty_perf_of_smooth_isProjBy
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_2d.hex_7b.Thm_GlobalTheory_T_lineBundle_trivial_basicOpen_of_trivial_fibre_product
import Theorems.hex_dd.hex_f0.Thm_GlobalTheory_TrivLocus_isClosed_trivLocus
import Theorems.hex_52.hex_6e.Thm_GlobalTheory_UniversalConstants_bijective_appTop_baseChange
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.AbLaw.CubeGen
noncomputable section
open GlobalTheory GlobalTheory.CubeLocal
variable {S : Scheme.{0}} (X Y Z : Over S)
variable {X Y Z}
namespace GlobalTheory.CubeLocal
theorem _root_.solution :
    ∀ (k : Type) [Field k] (X Y Z : Over (Sp k)) (x₀ : 𝟙_ (Over (Sp k)) ⟶ X) (y₀ : 𝟙_ (Over (Sp k)) ⟶ Y) (z₀ : 𝟙_ (Over (Sp k)) ⟶ Z), Smooth X.hom → Smooth Y.hom → IsProper X.hom → IsProper Y.hom → IsProjBy X.hom → IsProjBy Y.hom → GeometricallyIntegral X.hom → GeometricallyIntegral Y.hom → ConnectedSpace Z.left → ∀ M : LB (X ⊗ Y ⊗ Z).left, M.IsLB → Triv (M.pull (lift (toUnit (Y ⊗ Z) ≫ x₀) (𝟙 (Y ⊗ Z))).left) → Triv (M.pull (lift (fst X Z) (lift (toUnit (X ⊗ Z) ≫ y₀) (snd X Z))).left) → Triv (M.pull (lift (fst X Y) (lift (snd X Y) (toUnit (X ⊗ Y) ≫ z₀))).left) → ∀ z : Z.left, ∃ V : Z.left.Opens, z ∈ V ∧ Triv (M.pull ((snd X (Y ⊗ Z) ≫ snd Y Z).left ⁻¹ᵁ V).ι) := by
  intro k _ X Y Z x₀ y₀ z₀ sX sY pX pY jX jY iX iY cZ M hM f₁ f₂ f₃
  have smXY : Smooth (X ⊗ Y).hom := by
    change Smooth (pullback.fst X.hom Y.hom ≫ X.hom); infer_instance
  have prXY : IsProper (X ⊗ Y).hom := by
    change IsProper (pullback.fst X.hom Y.hom ≫ X.hom); infer_instance
  have gcXY : GeometricallyConnected (X ⊗ Y).hom := by
    change GeometricallyConnected (pullback.fst X.hom Y.hom ≫ X.hom)
    have := geometricallyConnected_of_integral X.hom
    have := geometricallyConnected_of_integral Y.hom
    exact GeometricallyConnected.comp _ _
  have giXY : GeometricallyIntegral (X ⊗ Y).hom :=
    GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ _ smXY gcXY
  have H := fibTriv_clopen M (fun _ : PUnit => 𝟙 _) (fun _ => 1) (snd X (Y ⊗ Z) ≫ snd Y Z).left (fun R _ j => by
    obtain ⟨q, hq, q₀, q₁⟩ := exists_triple_chart X Y Z j
    obtain ⟨m, hm⟩ := exists_pair_chart X Y (j ≫ Z.hom)
    obtain ⟨x₁, hx⟩ := exists_section_baseChange (j ≫ Z.hom) x₀
    obtain ⟨y₁, hy⟩ := exists_section_baseChange (j ≫ Z.hom) y₀
    let B := (Over.pullback (j ≫ Z.hom)).obj X
    let C := (Over.pullback (j ≫ Z.hom)).obj Y
    have hB : IsPullback (pullback.fst X.hom (j ≫ Z.hom)) B.hom X.hom (j ≫ Z.hom) := IsPullback.of_hasPullback _ _
    have hC : IsPullback (pullback.fst Y.hom (j ≫ Z.hom)) C.hom Y.hom (j ≫ Z.hom) := IsPullback.of_hasPullback _ _
    have sB : Smooth B.hom := MorphismProperty.of_isPullback hB sX
    have sC : Smooth C.hom := MorphismProperty.of_isPullback hC sY
    have pB : IsProper B.hom := MorphismProperty.of_isPullback hB pX
    have pC : IsProper C.hom := MorphismProperty.of_isPullback hC pY
    have sm : Smooth (B ⊗ C).hom := MorphismProperty.of_isPullback hm smXY
    have pr : IsProper (B ⊗ C).hom := MorphismProperty.of_isPullback hm prXY
    have gi : GeometricallyIntegral (B ⊗ C).hom := MorphismProperty.of_isPullback hm giXY
    have pj : IsProjBy (B ⊗ C).hom := by
      obtain ⟨g₀, hg⟩ := Spec.map_surjective (j ≫ Z.hom)
      have hm' := hm
      conv at hm' => arg 4; rw [← hg]
      exact GlobalTheory.AbLaw.isProjBy_baseChange k R g₀.hom _ _ _ _ _ hm' (GlobalTheory.AbLaw.isProjBy_tensor k X Y jX jY)
    have hN : (LB.LinComb M (fun _ : PUnit => q ≫ 𝟙 _) (fun _ => 1)).IsLB := DVR.linComb_isLB _ hM _ _
    have pf := GlobalTheory.AbLaw.nonempty_perf_of_smooth_isProjBy R _ _ sm pj
    refine ⟨_, q, (B ⊗ C).hom, hq,
      GlobalTheory.TrivLocus.isClosed_trivLocus R _ _ _ hN (pf _ hN) (pf _ (isLB_pw hN _)) pr gi,
      fun F _ g W π f' => GlobalTheory.T.lineBundle_trivial_basicOpen_of_trivial_fibre_product R B C x₁ y₁ inferInstance inferInstance pB pC
        (bijective_appTop_baseChange X x₀ pX iX hB) (bijective_appTop_baseChange Y y₀ pY iY hC)
        (bijective_appTop_baseChange (X ⊗ Y) (lift x₀ y₀) prXY giXY hm) _ hN (pf _ hN) ?_ ?_ F g W π f'⟩
    · rw [triv_pull_comp_iff]
      refine trivAt_face₂ f₂ _ (B.hom ≫ j ≫ Z.hom) ?_
      rw [Category.assoc, q₁, ← Category.assoc, ← Over.comp_left, lift_snd]
      exact hy B
    · rw [triv_pull_comp_iff]
      refine trivAt_face₁ f₁ _ (C.hom ≫ j ≫ Z.hom) ?_
      rw [Category.assoc, q₀, ← Category.assoc, ← Over.comp_left, lift_fst]
      exact hx C)
  have hclopen : IsClopen (fibTriv M (fun _ : PUnit => 𝟙 _) (fun _ => 1) (snd X (Y ⊗ Z) ≫ snd Y Z).left) :=
    ⟨H.2, by rw [H.1.antisymm (locTriv_subset _ _ _ _)]; exact isOpen_locTriv _ _ _ _⟩
  have ne : (fibTriv M (fun _ : PUnit => 𝟙 _) (fun _ => 1) (snd X (Y ⊗ Z) ≫ snd Y Z).left).Nonempty := by
    let g : Spec (CommRingCat.of k) ⟶ Z.left := z₀.left
    refine ⟨g (default : PrimeSpectrum k), k, inferInstance, g, _, _, _, ⟨_, rfl⟩,
      IsPullback.of_hasPullback (snd X (Y ⊗ Z) ≫ snd Y Z).left g, ?_⟩
    exact trivAt_face₃ f₃ _ (pullback.snd _ g) pullback.condition
  intro z
  obtain ⟨V, hV, hT⟩ := H.1 ((hclopen.eq_univ ne).ge (Set.mem_univ z))
  exact ⟨V, hV, (trivAt_id_iff M _).1 hT⟩
end GlobalTheory.CubeLocal
