-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.E8Fibration.PrimPic.cube_class_e8Bundle_eighth_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:52:24.253474+00:00
-- url     : https://prove2.me/submissions/6465948f-8f14-4ebb-a6b2-3943f107dc7f

import Mathlib
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsE8WeightedBundle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_f3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ActionProductEqOne
import Theorems.hex_bb.hex_b3.Thm_GlobalTheory_Poinc_Sep_E8Fibration_PrimPic_bil_mul
import Theorems.hex_c5.hex_46.Thm_GlobalTheory_Poinc_Sep_E8Fibration_PrimPic_cechPicard_pullback_e8Bundle_class
import Theorems.hex_d6.hex_ab.Thm_GlobalTheory_Poinc_Sep_E8Fibration_PrimPic_cls_cube2
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.E8Fibration GlobalTheory.Poinc.Sep.E8Fibration.PrimPic
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.Poinc.Sep.E8Fibration.PrimPic
theorem _root_.solution (W : Matrix (Fin 8) (Fin 8) ℤ) {A : Over S} [GrpObj A] [IsCommMonObj A] (pr : Fin 8 → (A ⟶ B))
    (hpr : ∀ a, IsMonHom (pr a)) (L : LB A.left) (hL : L.IsLB) (M : RigLB B) (cub : CubicalStr B M)
    (h : IsE8WeightedBundle W pr L M.L) {T : Over S} (u v : T ⟶ A) (hc : (cubeLB A ![u, v] L).IsLB) :
    GlobalTheory.CechPic.cls (cubeLB A ![u, v] L) hc =
      bil (GlobalTheory.CechPic.cls M.L M.isLB) (e8 W) (fun a => u ≫ pr a) (fun b => v ≫ pr b) := by
  rw [cls_cube2 L hL u v hc, cechPicard_pullback_e8Bundle_class W pr L hL M h, cechPicard_pullback_e8Bundle_class W pr L hL M h, cechPicard_pullback_e8Bundle_class W pr L hL M h,
    cechPicard_pullback_e8Bundle_class W pr L hL M h]
  have hm : (fun a => (u * v) ≫ pr a) = (fun a => u ≫ pr a) * (fun a => v ≫ pr a) := funext fun a => by
    haveI := hpr a; exact MonObj.mul_comp u v (pr a)
  have h1 : (fun a => (1 : T ⟶ A) ≫ pr a) = 1 := funext fun a => by
    haveI := hpr a; exact MonObj.one_comp (pr a)
  rw [hm, h1]
  exact bil_mul M cub W _ _
end GlobalTheory.Poinc.Sep.E8Fibration.PrimPic
