-- Prove2me | solution 1 for Formalism.L2.Pj.ball_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:27.987179+00:00
-- url     : https://prove2.me/submissions/768e753a-fc47-4759-9bc9-5564b2e824dd

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Theorems.hex_25.hex_ec.Thm_Formalism_L2_Pj_inclusion_smul_cusp_eq_mul
import Theorems.hex_41.hex_59.Thm_P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6b.hex_c5.Thm_Formalism_L2_Pj_CurveModel_fractionToIntegralSection_smul_eq
import Theorems.hex_93.hex_39.Thm_Formalism_L2_Pj_CurveModel_isGen
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1b.hex_d5.Thm_Formalism_L2_Pj_SecPt_lift_Jid
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne
import Theorems.hex_25.hex_be.Thm_Formalism_L2_Pj_isUnit_toOsK_of_lift
import Theorems.hex_c2.hex_03.Thm_Formalism_L2_Pj_nval_alg_nonneg
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_97.hex_68.Thm_Formalism_L2_Pj_toE_add_coe
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d4.hex_81.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coord_smul_self
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_37.hex_64.Thm_P2M_Formalism_L2_Pj_CurveModel_coe_smul__06d79318fbef
import Theorems.hex_cd.hex_76.Thm_P2M_Formalism_L2_Pj__W_Jid_2c8032b400bf
import Theorems.hex_4e.hex_63.Thm_P2M_Formalism_L2_Pj_toE_nonneg__8ae25d4959a1
import Theorems.hex_04.hex_de.Thm_P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution {g0 : B.Cusp j wF} (C : CurveModel G la g0) (FP FQ : ↥(Frac0 (xplus X E hM) la G.w))
    (hval : ∀ ζ, (hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w) ≠ 0 ∧
      (hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w) ≠ 0 ∧
      vV (hsW hw ζ).T.V ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w)) +
        vV (hsW hw ζ).T.V ((hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0))) =
        vV (hsW hw ζ).T.V ((hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w)))
    {v : LamL (hsW hw)} (hv : ιW (hsW hw) (FQ : Lw (xplus X E hM) la G.w) * v = 1)
    (hlift : ∀ g : ↥(Frac0 (xplus X E hM) la G.w),
      (∀ ζ, 0 ≤ nval (hw ζ).T.V 1 ((hw ζ).toSecPt.lift (g : Lw (xplus X E hM) la G.w))) →
      ∃ (f d : ↥(Frac0 (xplus X E hM) la G.w)) (hd : ∀ ζ, (hw ζ).toSecPt.lift (d : Lw (xplus X E hM) la G.w) ≠ 0),
        toOsK (xplus X E hM) la G.w f = toOsK (xplus X E hM) la G.w d * toOsK (xplus X E hM) la G.w g ∧
        ∀ (l : List (Idx D j G.N →₀ ℕ)) (ζ : PtsG G la),
          0 ≤ nval (hw ζ).T.V 1 (evL (fun ζ => (hw ζ).toSecPt) ζ (hdList (fun ζ => (hw ζ).toSecPt) l
            (ιW (fun ζ => (hw ζ).toSecPt) (f : Lw (xplus X E hM) la G.w) *
              ↑(isUnit_of_lift_ne (fun ζ => (hw ζ).toSecPt) hd).unit⁻¹))))
    (a : SectionSheafQuotient (xplus X E hM) la G.w wF) (ha : a ∈ (secQ y (hsW hw) g0).A0) :
    ∃ r ∈ RGW hw, ∃ x : ↥(HK (xplus X E hM) la G.w wF), toA0K (xplus X E hM) la G.w wF x = a ∧
      ιW (hsW hw) (x : Lw (xplus X E hM) la G.w) - r * ((ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * v) * g0L hw g0) ∈
        IW hw := by
  set e' := (ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * v) * g0L hw g0 with he'
  have hball : a ∈ ball (unifO (xplus X E hM) la G.N) (secQ y (hsW hw) g0).e (secQ y (hsW hw) g0).c := ha
  clear ha
  induction hball using Submodule.span_induction with
  | zero => exact ⟨0, (RGW hw).zero_mem, 0, map_zero _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨r1, hr1, x1, hx1, h1⟩ := iha
    obtain ⟨r2, hr2, x2, hx2, h2⟩ := ihb
    refine ⟨r1 + r2, (RGW hw).add_mem hr1 hr2, x1 + x2, by rw [map_add, hx1, hx2], ?_⟩
    have e : ιW (hsW hw) ((x1 + x2 : ↥(HK (xplus X E hM) la G.w wF)) : Lw (xplus X E hM) la G.w) - (r1 + r2) * e' =
        (ιW (hsW hw) (x1 : Lw (xplus X E hM) la G.w) - r1 * e') +
          (ιW (hsW hw) (x2 : Lw (xplus X E hM) la G.w) - r2 * e') := by
      rw [Submodule.coe_add, map_add]; ring
    rw [e]; exact Ideal.add_mem _ h1 h2
  | smul b a _ iha =>
    obtain ⟨r, hr, x, hx, hxr⟩ := iha
    obtain ⟨fb, hfb⟩ := toOsK_surjective (xplus X E hM) la G.w (b : OsK (xplus X E hM) la G.w)
    have hint : ∀ ζ, 0 ≤ nval (hw ζ).T.V 1 ((hw ζ).toSecPt.lift (fb : Lw (xplus X E hM) la G.w)) := fun ζ => by
      rw [show (hw ζ).toSecPt.lift (fb : Lw (xplus X E hM) la G.w) = _ from (hw ζ).evW fb b hfb]
      exact nval_alg_nonneg _
    obtain ⟨f, d, hd, hfd, hint'⟩ := hlift fb hint
    set u : LamL (hsW hw) := ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹ with hu
    have hdu : ιW (hsW hw) (d : Lw (xplus X E hM) la G.w) * u = 1 := IsUnit.mul_val_inv _
    have hrb : ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * u ∈ RGW hw := mem_RG_of' hw C f d hd hint'
    have hz : fb * d - f ∈ Jid (xplus X E hM) la G.w := by
      rw [← toOsK_eq_zero_iff, map_sub, map_mul, hfd, hfb]; ring
    have hzI := ιW_Jid hw hz
    push_cast at hzI
    refine ⟨ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * u * r, (RGW hw).mul_mem hrb hr, fb • x, ?_, ?_⟩
    · rw [CurveModel.fractionToIntegralSection_smul_eq, hfb, hx]; rfl
    · rw [CurveModel.coe_smul', map_mul]
      have e : ιW (hsW hw) (fb : Lw (xplus X E hM) la G.w) * ιW (hsW hw) (x : Lw (xplus X E hM) la G.w) -
          ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * u * r * e' =
          ιW (hsW hw) (fb : Lw (xplus X E hM) la G.w) * (ιW (hsW hw) (x : Lw (xplus X E hM) la G.w) - r * e') +
            (u * (r * e')) * ιW (hsW hw) ((fb : Lw (xplus X E hM) la G.w) * (d : Lw (xplus X E hM) la G.w) -
              (f : Lw (xplus X E hM) la G.w)) := by
        rw [map_sub, map_mul]
        linear_combination (-(ιW (hsW hw) (fb : Lw (xplus X E hM) la G.w) * r * e')) * hdu
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxr) (Ideal.mul_mem_left _ _ hzI)
  | mem a ha =>
    have hgen : IsGen (OsK (xplus X E hM) la G.w) (secQ y (hsW hw) g0).e := C.isGen
    set c : OsK (xplus X E hM) la G.w := coord (secQ y (hsW hw) g0).e a with hc
    obtain ⟨fc, hfc⟩ := toOsK_surjective (xplus X E hM) la G.w c
    obtain ⟨bp, hbp⟩ := (isUnit_toOsK_of_lift hw C FP (fun ζ => (hval ζ).1)).exists_right_inv
    obtain ⟨vp, rfl⟩ := toOsK_surjective (xplus X E hM) la G.w bp
    have hvp : ∀ ζ, (hsW hw ζ).lift (vp : Lw (xplus X E hM) la G.w) =
        ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w))⁻¹ := by
      intro ζ
      have hz : FP * vp - 1 ∈ Jid (xplus X E hM) la G.w := by
        rw [← toOsK_eq_zero_iff, map_sub, map_one, map_mul, hbp, sub_self]
      have h0 := (hsW hw ζ).lift_Jid hz
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, map_sub, map_mul, map_one, sub_eq_zero] at h0
      exact eq_inv_of_mul_eq_one_right h0
    set g := fc * FQ * vp with hg
    have hgint : ∀ ζ, 0 ≤ nval (hw ζ).T.V 1 ((hw ζ).toSecPt.lift (g : Lw (xplus X E hM) la G.w)) := by
      intro ζ
      obtain ⟨hP0, hQ0, hPQ⟩ := hval ζ
      have h1 : (hw ζ).toSecPt.lift (g : Lw (xplus X E hM) la G.w) =
          (hsW hw ζ).lift (fc : Lw (xplus X E hM) la G.w) *
            ((hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w) * ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w))⁻¹) := by
        rw [hg, Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, hvp ζ, mul_assoc]
      have hne : (hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w) *
          ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w))⁻¹ ≠ 0 := mul_ne_zero hQ0 (inv_ne_zero hP0)
      have hvq : vV (hsW hw ζ).T.V ((hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w) *
          ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w))⁻¹) =
          vV (hsW hw ζ).T.V ((hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0))) := by
        rw [vV_mul hQ0 (inv_ne_zero hP0), vV_inv' hP0]; omega
      have hord := (hsW hw ζ).ord fc
      rw [hfc] at hord
      have hm := ha ζ
      simp only [ordV] at hm
      have h2 := toE_nonneg' hm
      rw [toE_add_coe] at h2
      have h3 : ((secQ y (hsW hw) g0).c ζ : ℤ) = vV (hsW hw ζ).T.V ((hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0))) := rfl
      rw [h3] at h2
      change 0 ≤ nval (hsW hw ζ).T.V 1 ((hsW hw ζ).lift (g : Lw (xplus X E hM) la G.w))
      rw [h1, nval_mul, nval_of_ne hne, hvq, ← hord]
      simpa using h2
    obtain ⟨f, d, hd, hfd, hint'⟩ := hlift g hgint
    set u : LamL (hsW hw) := ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹ with hu
    have hdu : ιW (hsW hw) (d : Lw (xplus X E hM) la G.w) * u = 1 := IsUnit.mul_val_inv _
    have hz : fc * d * FQ - f * FP ∈ Jid (xplus X E hM) la G.w := by
      rw [← toOsK_eq_zero_iff, map_sub, map_mul, map_mul, map_mul, hfd, hg, map_mul, map_mul, hfc]
      linear_combination (-(c * toOsK (xplus X E hM) la G.w d * toOsK (xplus X E hM) la G.w FQ)) * hbp
    have hzI := ιW_Jid hw hz
    push_cast at hzI
    refine ⟨ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * u, mem_RG_of' hw C f d hd hint', fc • g0H g0, ?_, ?_⟩
    · rw [CurveModel.fractionToIntegralSection_smul_eq, hfc]
      exact coord_smul_self hgen a
    · rw [inclusion_smul_cusp_eq_mul, he']
      have e : ιW (hsW hw) (fc : Lw (xplus X E hM) la G.w) * g0L hw g0 -
          ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * u * (ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * v * g0L hw g0) =
          (g0L hw g0 * u * v) * ιW (hsW hw) ((fc : Lw (xplus X E hM) la G.w) * (d : Lw (xplus X E hM) la G.w) *
            (FQ : Lw (xplus X E hM) la G.w) - (f : Lw (xplus X E hM) la G.w) * (FP : Lw (xplus X E hM) la G.w)) := by
        rw [map_sub, map_mul, map_mul, map_mul]
        linear_combination (-(g0L hw g0 * ιW (hsW hw) (fc : Lw (xplus X E hM) la G.w))) * hdu +
          (-(g0L hw g0 * ιW (hsW hw) (fc : Lw (xplus X E hM) la G.w) * ιW (hsW hw) (d : Lw (xplus X E hM) la G.w) * u)) * hv
      rw [e]
      exact Ideal.mul_mem_left _ _ hzI
end Formalism.L2.Pj
