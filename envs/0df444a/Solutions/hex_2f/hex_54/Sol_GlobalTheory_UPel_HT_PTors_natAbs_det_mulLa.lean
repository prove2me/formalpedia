-- Prove2me | solution 1 for GlobalTheory.UPel.HT.PTors.natAbs_det_mulLa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:01:15.89046+00:00
-- url     : https://prove2.me/submissions/b99fffb0-fb6e-4d39-a2e2-4e77a6539fa3

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsion
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_UPel_HT_PTors_exists_mul_eq_nat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_53.hex_70.Thm_GlobalTheory_UPel_HT_EtLev_latQuot_free
import Theorems.hex_b8.hex_78.Thm_GlobalTheory_UPel_HT_EtLev_mem_smul_top_iff_wSub
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.PTors
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT.PTors
theorem _root_.solution (w : Ideal (𝓞 D.F)) (hw : w.IsMaximal) (H : ℕ) (c : 𝓞 D.F) (hc : c ≠ 0)
    (hH : w ^ H = Ideal.span {c}) :
    letI := D.freeLa
    letI := D.finLa
    (LinearMap.det (mulLa D c)).natAbs = Nat.card (𝓞 D.F ⧸ w) ^ (H * (D.m * D.n)) := by
  letI := D.freeLa
  letI := D.finLa
  letI : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O)
  have hinj : Function.Injective (mulLa D c) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨c', n, hn, h⟩ := exists_mul_eq_nat c hc
    have h1 : (n : ℤ) • y = 0 := by
      have h2 : (c' * c) • y = 0 := by
        rw [mul_smul]
        exact (congrArg (c' • ·) hy).trans (smul_zero _)
      rwa [h, Nat.cast_smul_eq_nsmul, ← natCast_zsmul] at h2
    exact (smul_eq_zero.1 h1).resolve_left (Int.natCast_ne_zero.2 hn)
  have h := Submodule.natAbs_det_equiv (LinearMap.range (mulLa D c)) (LinearEquiv.ofInjective _ hinj)
  have e : (LinearMap.range (mulLa D c)).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective _ hinj : D.La ≃ₗ[ℤ] LinearMap.range (mulLa D c)) :
        D.La →+ LinearMap.range (mulLa D c)) = mulLa D c := LinearMap.ext fun _ => rfl
  rw [e] at h
  obtain ⟨g, hgs, -, hgk⟩ := GlobalTheory.UPel.HT.EtLev.latQuot_free p D w H hw
  have hker : LinearMap.range (mulLa D c) = LinearMap.ker g.toIntLinearMap := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change _ ↔ g y = 0
    rw [hgk, ← GlobalTheory.UPel.HT.EtLev.mem_smul_top_iff_wSub, hH, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Submodule.mem_top, hz⟩, fun ⟨z, _, hz⟩ => ⟨z, hz⟩⟩
  rw [h, hker, Nat.card_congr (g.toIntLinearMap.quotKerEquivOfSurjective hgs).toEquiv, Nat.card_fun,
    Nat.card_fin, pow_mul _ H, ← Submodule.cardQuot_apply (w ^ H), ← Ideal.absNorm_apply, map_pow,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]
end GlobalTheory.UPel.HT.PTors
