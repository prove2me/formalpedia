-- Prove2me | solution 1 for GlobalTheory.MumCmp.Uniq.pmaps_of_mapsAtExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:04.975246+00:00
-- url     : https://prove2.me/submissions/820297a4-e1d7-424d-b988-b62f90df4806

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_fa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegOfSameTorusTwist
import Theorems.hex_a1.hex_43.Thm_GlobalTheory_MumCmp_Uniq_gm_mapsAtExp
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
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
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.Uniq
variable {X X' X'' : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {J : Type} [Fintype J]
namespace GlobalTheory.MumCmp.Uniq
theorem _root_.solution (hL : L.IsLB) {pr : J → (X' ⟶ X)} {ε : J → ℤ} {F : X'' ⟶ X'} {pr'' : J → (X'' ⟶ X)}
    (hpr : ∀ i, pr'' i = F ≫ pr i) {w : LB.Iso L' (LB.LinComb L pr ε)} {w'' : LB.Iso L'' (LB.LinComb L pr'' ε)}
    {w' : LB.Iso L'' (L'.pull F)}
    (T : ∀ (Y : Scheme.{0}) (f : Y ⟶ X'') (y : Y) (j : J → L.ι) (i : L'.ι) (k : L''.ι),
      f y ∈ LB.wchart L pr'' j → F (f y) ∈ L'.U i → f y ∈ L''.U k →
      gv w'' f y j k = gv w (f ≫ F) y j i * gw w' f y i k)
    {Y : Scheme.{0}} {p : Y ⟶ X'} {p'' : Y ⟶ X''} (hp : p'' ≫ F = p) {n : ℤ}
    {a : LB.Gen (LB.LinComb L' (K := PUnit) (fun _ => p) (fun _ => n))}
    {a'' : LB.Gen (LB.LinComb L'' (K := PUnit) (fun _ => p'') (fun _ => n))}
    {b : LB.Gen (LB.LinComb L (K := J) (fun i => p ≫ pr i) (fun i => n * ε i))}
    {b'' : LB.Gen (LB.LinComb L (K := J) (fun i => p'' ≫ pr'' i) (fun i => n * ε i))}
    (h : MapsAtExp L L' pr ε w p n a b) (h'' : MapsAtExp L L'' pr'' ε w'' p'' n a'' b'')
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (I : (Z ⟶ X) → L.ι), Good L z I → val b r z I = val b'' r z I) :
    PMaps w' (K := PUnit) (fun _ => p'') (fun _ => p) (fun _ => n) a'' a (𝟙 Y) := by
  obtain rfl : pr'' = fun i => F ≫ pr i := funext hpr
  subst hp
  intro Z r z P Q hP hQ
  choose I hI using fun χ : Z ⟶ X => exists_chart hL (χ z)
  have e := H Z r z I hI
  rw [val_of b r z I (fun i => I (r ≫ p'' ≫ F ≫ pr i)) (fun i => by rw [Category.assoc]),
    val_of b'' r z I (fun i => I (r ≫ p'' ≫ F ≫ pr i)) (fun i => rfl)] at e
  have m : ∀ i, pr i (F (p'' (r z))) ∈ L.U (I (r ≫ p'' ≫ F ≫ pr i)) := fun i => hI (r ≫ p'' ≫ F ≫ pr i)
  rw [gm_mapsAtExp h r z _ (P PUnit.unit) (Set.mem_iInter.2 m) (hP PUnit.unit),
    gm_mapsAtExp h'' r z _ (Q PUnit.unit) (Set.mem_iInter.2 m) (hQ PUnit.unit),
    T Z (r ≫ p'') z _ (P PUnit.unit) (Q PUnit.unit) (Set.mem_iInter.2 m) (hP PUnit.unit) (hQ PUnit.unit),
    mul_zpow, Category.assoc, _root_.mul_assoc] at e
  rw [Category.comp_id, Fintype.prod_unique]
  exact mul_left_cancel e
end GlobalTheory.MumCmp.Uniq
