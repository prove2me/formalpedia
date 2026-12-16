-- Prove2me | solution 1 for GlobalTheory.SumDeg.cubV_sCub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:01:10.052775+00:00
-- url     : https://prove2.me/submissions/86fe4d71-c301-4677-afc5-78a983ffe75a

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_a8.hex_6d.Thm_GlobalTheory_SumDeg_groupObj_lift3_comp_tensorCube_monHom
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
namespace GlobalTheory.SumDeg
theorem _root_.solution (hL : (sL D₁ D₂ P a₁ a₂).IsLB) {T : Over (Spec (CommRingCat.of R))} {z : T.left} {J}
    (hJ : Good (sL D₁ D₂ P a₁ a₂) z J) {J₁} (hJ₁ : Good D₁.P.L z J₁) {J₂} (hJ₂ : Good D₂.P.L z J₂)
    (x x' y : T ⟶ P.A) (h : (T.left ⟶ P.A.left) → (T.left.presheaf.stalk z)ˣ)
    (hh : h = chg₂ D₁.P.L D₂.P.L a₁.left a₂.left z J J₁ J₂) :
    cubV (sCub D₁ D₂ P a₁ a₂ hL) z J x x' y =
      h (x * x' * y).left * (h (x * x').left)⁻¹ * (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ * h x.left * h x'.left *
        h y.left * (h (1 : T ⟶ P.A).left)⁻¹ *
      (cubV D₁.cub z J₁ (x ≫ a₁) (x' ≫ a₁) (y ≫ a₁) * cubV D₂.cub z J₂ (x ≫ a₂) (x' ≫ a₂) (y ≫ a₂)) := by
  subst hh
  refine (val_extGen D₁.P.L D₂.P.L a₁.left a₂.left (thφ P.A (x3 P.A)) thε
    (a₁ ⊗ₘ a₁ ⊗ₘ a₁).left (thφ D₁.P.A (x3 D₁.P.A)) (fun I => (CubeMap.ofHom a₁).psum_comm I.down) D₁.cub.t
    (a₂ ⊗ₘ a₂ ⊗ₘ a₂).left (thφ D₂.P.A (x3 D₂.P.A)) (fun I => (CubeMap.ofHom a₂).psum_comm I.down) D₂.cub.t
    D₁.cub.isGen D₂.cub.isGen (lift x (lift x' y)).left hJ hJ₁ hJ₂).trans
    (congrArg₂ (· * ·) (prod_cub x x' y _) ?_)
  rw [groupObj_lift3_comp_tensorCube_monHom, groupObj_lift3_comp_tensorCube_monHom]
  rfl
end GlobalTheory.SumDeg
