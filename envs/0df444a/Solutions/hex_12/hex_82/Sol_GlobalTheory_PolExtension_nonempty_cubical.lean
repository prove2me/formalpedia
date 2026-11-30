-- Prove2me | solution 1 for GlobalTheory.PolExtension.nonempty_cubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:13:15.624986+00:00
-- url     : https://prove2.me/submissions/b70c3d09-9117-4999-8122-454c80422cbc

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_d0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalExtendsAndExtendGen
import Definitions.hex_db.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CorrOfGenericOfIsSeparated
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalSymmetricExtension
import Theorems.hex_da.hex_95.Thm_GlobalTheory_PolExtension_isCub_of_surjective
import Theorems.hex_c5.hex_b2.Thm_GlobalTheory_PolExtension_isCub_mul_diff
import Theorems.hex_b0.hex_54.Thm_GlobalTheory_PolExtension_nonempty_cubical_of_generic
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_CubeExtension_eSec_three
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_79.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubeMap_comp_proj_three
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CubTransport
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
variable [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] [GeometricallyConnected G.hom]
  {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {F : A.left ⟶ G.left}
namespace GlobalTheory.PolExtension
theorem _root_.solution (hE : cubical_extendsSt.{0}) (gp : IsGrpPullback A G (etaK V K) F) (L : RigLB G)
    {M : RigLB A} (c : CubicalStr A M) (w : LB.Iso M.L (L.L.pull F)) (hw : w.IsGen) :
    Nonempty (CubicalStr G L) := by
  have hp := gp.1
  obtain ⟨t₁, ht₁, v₁⟩ := exists_up ((isGen_iff w).1 hw) L.isLB M.isLB (φ' := thφ A (x3 A)) (ε := thε) c.t c.isGen
  let P : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd (G3 G).hom (etaK V K))
  let x : Fin 3 → (P ⟶ A) := fun i => Over.homMk
    (hp.lift (pullback.fst _ _ ≫ (x3 G i).left) P.hom (by
      rw [Category.assoc, Over.w]; exact pullback.condition)) (hp.lift_snd _ _ _)
  have hx : ∀ i, (x i).left ≫ F = pullback.fst _ _ ≫ (x3 G i).left := fun i => hp.lift_fst _ _ _
  let l : P ⟶ G3 A := lift (x 0) (lift (x 1) (x 2))
  have lx : ∀ i, l ≫ x3 A i = x i := fun i => by fin_cases i <;> simp [l, x3]
  have f3 : ∀ i, (cubeMapOf gp).F3 ≫ (x3 G i).left = (x3 A i).left ≫ F := cubeMap_comp_proj_three (cubeMapOf gp)
  have hl : l.left ≫ (cubeMapOf gp).F3 = genericFiberCubeInclusion V K G := hom_ext_triple _ fun i => by
    rw [Category.assoc, f3, ← Category.assoc, ← Over.comp_left, lx, hx]
  let κ : (G3 A).left ⟶ pullback (G3 G).hom (etaK V K) := pullback.lift (cubeMapOf gp).F3 (G3 A).hom
    (Over.w (lift (pushPt hp.w (x3 A 0)) (lift (pushPt hp.w (x3 A 1)) (pushPt hp.w (x3 A 2)))))
  have κ₁ : κ ≫ genericFiberCubeInclusion V K G = (cubeMapOf gp).F3 := pullback.lift_fst _ _ _
  have κ₂ : κ ≫ l.left = 𝟙 _ := hom_ext_triple _ fun i => by
    rw [Category.assoc, ← Over.comp_left, lx, Category.id_comp]
    refine hp.hom_ext ?_ ?_
    · rw [Category.assoc, hx, ← Category.assoc]
      exact (congrArg (· ≫ _) κ₁).trans (f3 i)
    · rw [Category.assoc, Over.w, Over.w]
      exact pullback.lift_snd _ _ _
  obtain ⟨t₂, ht₂, v₂⟩ := exists_gen L.isLB (φ' := fun I => genericFiberCubeInclusion V K G ≫ thφ G (x3 G) I) (ε' := thε)
    (fun U _ k => Finset.prod_congr rfl fun I _ => congrArg (fun q => k q ^ thε I) (by
      show _ = genericFiberCubeInclusion V K G ≫ _
      rw [← hl, Category.assoc]
      exact congrArg (l.left ≫ ·) ((cubeMapOf gp).psum_comm I.down)))
    (LB.pullGen L.L _ _ t₁ l.left) (DVR.pullGen_isGen _ _ _ _ ht₁ _)
  have C : ∀ (T : Over (Spec (CommRingCat.of K))) (z : T.left) (J), Good L.L z J →
      IsCub (fun a b d : T ⟶ A => val t₂ ((lift a (lift b d)).left ≫ κ) z J) := by
    intro T z J hJ
    choose J' hJ' using fun χ : T.left ⟶ A.left => exists_chart M.isLB (χ z)
    refine isCub_mul_diff (isCub_cubV c hJ') (fun q => gw w q.left z (J (q.left ≫ F)) (J' q.left)) fun a b d => ?_
    refine (v₂ _ _ z J hJ).trans ((val_pull hJ _ _ _).trans ?_)
    rw [Category.assoc, κ₂, Category.comp_id]
    refine (v₁ _ _ z _ _ (hJ.mem _ _) (Good.mem hJ' _ _)).trans (congrArg₂ (· * ·) (Eq.trans ?_
      (prod_cub a b d (fun q => gw w q z (J (q ≫ F)) (J' q)))) rfl)
    exact Finset.prod_congr rfl fun I _ => by rw [Category.assoc]
  have q : ∀ (T : Over (Spec (CommRingCat.of K))) (a b d : T ⟶ A), (lift a (lift b d)).left ≫ (cubeMapOf gp).F3 =
      (lift (pushHom gp T a) (lift (pushHom gp T b) (pushHom gp T d))).left := fun T a b d => hom_ext_triple _ fun i => by
    rw [Category.assoc, cubeMap_comp_proj_three, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
    fin_cases i <;> simp [x3] <;> rfl
  obtain ⟨t, ⟨ht, htt⟩, -⟩ := hE V K G ((lift (1 : 𝟙_ _ ⟶ A) (lift 1 1)).left ≫ κ) (by
      rw [Category.assoc, κ₁, q, map_one, CubeExtension.eSec_three]
      refine hom_ext_triple _ fun i => ?_
      rw [Category.assoc, ← Over.comp_left, ← Over.comp_left]
      fin_cases i <;> simp [x3, Hom.one_def]) L t₂ (corr_of_val L.isLB fun y J hJ => by
      refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (val_one _).symm)
      rw [Category.id_comp]
      exact (C (𝟙_ _) y J hJ).face 1 1) ht₂
  refine nonempty_cubical_of_generic (K := K) L t ht fun T z J hJ => isCub_of_surjective (pushHom gp T) (fun a => ?_) ?_
  · exact ⟨Over.homMk (hp.lift a.left T.hom (Over.w a)) (hp.lift_snd _ _ _), Over.OverMorphism.ext (hp.lift_fst _ _ _)⟩
  · refine (congrArg IsCub (funext fun a => funext fun b => funext fun d => ?_)).mpr (C T z J hJ)
    rw [← htt]
    refine Eq.trans ?_ (val_pull hJ _ _ _).symm
    rw [Category.assoc, κ₁, q]
    rfl
end GlobalTheory.PolExtension
