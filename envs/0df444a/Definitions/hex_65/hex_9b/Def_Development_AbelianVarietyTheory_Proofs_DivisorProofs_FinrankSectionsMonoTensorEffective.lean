-- Prove2me | Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsMonoTensorEffective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSectionsMonoTensorEffective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:31:50.355902+00:00
-- url     : https://prove2.me/theorems/659bf2cb-e0ba-5522-a5a2-c10593e119da
-- title:
--   Finrank Sections Mono Tensor Effective
-- statement:
--   Definitions and structural lemmas for Finrank Sections Mono Tensor Effective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSectionsMonoTensorEffective.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteMonotoneGrowth
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_f6.hex_8d.Thm_GlobalTheory_AffineThickening_rs_rs
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_2c.Thm_GlobalTheory_SS_OrdTwist_rs_rs
import Theorems.hex_4b.hex_f2.Thm_GlobalTheory_SS_Ord_rs_cst
import Theorems.hex_55.hex_f1.Thm_GlobalTheory_SS_Ord_rs_rs
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_32.Thm_GlobalTheory_SecAff_rs_rs
import Theorems.hex_e4.hex_a2.Thm_GlobalTheory_SectionsDescent_rs_rs
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.rs_rs


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TensMul
variable {K : Type} [Field K] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of K))
def mulSec {L D : LB Y} (s : LB.Sec D) (σ : LB.Sec L) : LB.Sec (tens L D) where
  f := fun p : L.ι × D.ι => rs Y (inf_le_left : L.U p.1 ⊓ D.U p.2 ≤ L.U p.1) (σ.f p.1) *
      rs Y (inf_le_right : L.U p.1 ⊓ D.U p.2 ≤ D.U p.2) (s.f p.2)
  compat := fun (p q : L.ι × D.ι) => by
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    have c₁ : L.U i ⊓ D.U j ⊓ (L.U k ⊓ D.U l) ≤ L.U i ⊓ L.U k :=
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    have c₂ : L.U i ⊓ D.U j ⊓ (L.U k ⊓ D.U l) ≤ D.U j ⊓ D.U l :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    have h₁ : rs Y (inf_le_left : L.U i ⊓ L.U k ≤ L.U i) (σ.f i) =
        (L.g i k).val * rs Y (inf_le_right : L.U i ⊓ L.U k ≤ L.U k) (σ.f k) := σ.compat i k
    have h₂ : rs Y (inf_le_left : D.U j ⊓ D.U l ≤ D.U j) (s.f j) =
        (D.g j l).val * rs Y (inf_le_right : D.U j ⊓ D.U l ≤ D.U l) (s.f l) := s.compat j l
    have h₁' := congrArg (rs Y c₁) h₁
    have h₂' := congrArg (rs Y c₂) h₂
    rw [map_mul, rs_rs, rs_rs] at h₁' h₂'
    change rs Y (inf_le_left : L.U i ⊓ D.U j ⊓ (L.U k ⊓ D.U l) ≤ L.U i ⊓ D.U j)
        (rs Y (inf_le_left : L.U i ⊓ D.U j ≤ L.U i) (σ.f i) * rs Y (inf_le_right : L.U i ⊓ D.U j ≤ D.U j) (s.f j)) =
      (rs Y c₁ (L.g i k).val * rs Y c₂ (D.g j l).val) *
        rs Y (inf_le_right : L.U i ⊓ D.U j ⊓ (L.U k ⊓ D.U l) ≤ L.U k ⊓ D.U l)
          (rs Y (inf_le_left : L.U k ⊓ D.U l ≤ L.U k) (σ.f k) * rs Y (inf_le_right : L.U k ⊓ D.U l ≤ D.U l) (s.f l))
    rw [map_mul, map_mul, rs_rs, rs_rs, rs_rs, rs_rs, h₁', h₂']
    ring
def mulLin {L D : LB Y} (s : LB.Sec D) : SecOnR f L ⊤ →ₗ[K] SecOnR f (tens L D) ⊤ :=
  GlobalTheory.VeryAmpleGrowth.linTop f (fun a => mulSec s (SecOnR.topEquiv f L a))
    (fun a b (p : L.ι × D.ι) => by
      change @Eq Γ(Y, L.U p.1 ⊓ D.U p.2) (rs Y _ ((SecOnR.topEquiv f L (a + b)).f p.1) * rs Y inf_le_right (s.f p.2))
        (rs Y inf_le_left ((SecOnR.topEquiv f L a).f p.1) * rs Y inf_le_right (s.f p.2) +
          rs Y inf_le_left ((SecOnR.topEquiv f L b).f p.1) * rs Y inf_le_right (s.f p.2))
      rw [GlobalTheory.VeryAmpleGrowth.top_add, map_add]
      exact add_mul _ _ _)
    (fun c a (p : L.ι × D.ι) => by
      change @Eq Γ(Y, L.U p.1 ⊓ D.U p.2) (rs Y inf_le_left ((SecOnR.topEquiv f L (c • a)).f p.1) * rs Y inf_le_right (s.f p.2))
        (cst f (L.U p.1 ⊓ D.U p.2) c * (rs Y (inf_le_left : L.U p.1 ⊓ D.U p.2 ≤ L.U p.1) ((SecOnR.topEquiv f L a).f p.1) *
          rs Y (inf_le_right : L.U p.1 ⊓ D.U p.2 ≤ D.U p.2) (s.f p.2)))
      rw [GlobalTheory.VeryAmpleGrowth.top_smul, map_mul, rs_cst]
      exact _root_.mul_assoc _ _ _)
end GlobalTheory.TensMul


