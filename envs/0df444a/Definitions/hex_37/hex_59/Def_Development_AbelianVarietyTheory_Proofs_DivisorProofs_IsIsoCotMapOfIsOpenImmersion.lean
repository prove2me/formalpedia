-- Prove2me | Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoCotMapOfIsOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoCotMapOfIsOpenImmersion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:10.88666+00:00
-- url     : https://prove2.me/theorems/3759bc79-59e5-5d24-923a-68107375a36f
-- title:
--   Is Iso Cot Map Of Is Open Immersion
-- statement:
--   Definitions and structural lemmas for Is Iso Cot Map Of Is Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoCotMapOfIsOpenImmersion.lean

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusStableGoodOpenOfWeightUnits
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_27.hex_69.Thm_GlobalTheory_MulUnramified_le_preimage_of_comp
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_PrimeSection_appLE_appLE
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_31.hex_96.Thm_GlobalTheory_QCoh_Qcqs_app_res
import Theorems.hex_67.hex_fc.Thm_GlobalTheory_SameZeroScheme_appLE_appLE
import Theorems.hex_ac.hex_4c.Thm_GlobalTheory_SameZeroScheme_appLE_resG
import Theorems.hex_11.hex_60.Thm_GlobalTheory_SameZeroScheme_resG_appLE
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusCot
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.DualPull (appLE_resG resG_appLE)
open GlobalTheory.Conormal GlobalTheory.SS.TorusSlice
def derOpen {S X Y : Scheme.{0}} {π : X ⟶ S} {e : S ⟶ X} {π' : Y ⟶ S} {e' : S ⟶ Y} {F : S.Modules}
    (φ : Y ⟶ X) [IsOpenImmersion φ] (w : φ ≫ π = π') (we : e' ≫ φ = e) (D : Der π e F) : Der π' e' F :=
  have hle : ∀ {W : Y.Opens} {V : S.Opens}, V ≤ e' ⁻¹ᵁ W → V ≤ e ⁻¹ᵁ (φ ''ᵁ W) := fun {W V} h =>
    (le_preimage_of_comp we).1 (by rwa [φ.preimage_image_eq])
  have hinj : ∀ W : Y.Opens, Function.Injective (φ.appLE (φ ''ᵁ W) W (φ.preimage_image_eq W).ge) := fun W => by
    rw [← Scheme.Hom.appIso_hom']
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hinv : ∀ (W : Y.Opens) (a : Γ(Y, W)),
      φ.appLE (φ ''ᵁ W) W (φ.preimage_image_eq W).ge ((φ.appIso W).inv a) = a := fun W a => by
    rw [← Scheme.Hom.appIso_hom']
    exact congrArg (fun ψ => ψ.hom a) (φ.appIso W).inv_hom_id
  { app {W V} h := (D.app (hle h)).comp (φ.appIso W).inv.hom.toAddMonoidHom
    res_app h h' f := D.res_app _ h' _
    app_res {W W' V} h k f := by
      refine (congrArg (D.app _) (hinj W' ?_)).trans (D.app_res _ (φ.image_mono k) _)
      refine (hinv _ _).trans ?_
      rw [appLE_resG, ← resG_appLE φ k (φ.preimage_image_eq W).ge]
      exact congrArg _ (hinv _ _).symm
    app_mul {W V} h f g := by
      refine (congrArg (D.app _) (map_mul (φ.appIso W).inv.hom f g)).trans ((D.app_mul _ _ _).trans ?_)
      rw [← appLE_appLE we (φ.preimage_image_eq W).ge h, ← appLE_appLE we (φ.preimage_image_eq W).ge h]
      erw [hinv, hinv]
      rfl
    app_base {W V U} h k a := by
      have k' : φ ''ᵁ W ≤ π ⁻¹ᵁ U :=
        (φ.image_mono ((le_preimage_of_comp w).2 k)).trans (φ.image_preimage_le _)
      refine (congrArg (D.app _) (hinj W ?_)).trans (D.app_base _ k' a)
      exact (hinv _ _).trans (appLE_appLE w _ _ _ a).symm }
section Geo
variable {S : Scheme.{0}} {T G B Y : Over S} [GrpObj T] [GrpObj G] [GrpObj B] {u : T ⟶ G} {q : G ⟶ B}
  [IsMonHom u] {j : Y ⟶ G} {σ : Y ⟶ T}
end Geo
end GlobalTheory.TorusCot
namespace GlobalTheory.TorusPart
open GlobalTheory.TorusCot GlobalTheory.QCoh
end GlobalTheory.TorusPart


