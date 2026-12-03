-- Prove2me | Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
-- name    : Formalism_LocalRingCardinality_FactDelDualNabla
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:52.658775+00:00
-- url     : https://prove2.me/theorems/59621438-69ea-595f-8d41-4ee1534e6234
-- title:
--   Fact Del Dual Nabla
-- statement:
--   Definitions and structural lemmas for Fact Del Dual Nabla, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/FactDelDualNabla.lean

import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_db.hex_bb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LpLower
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_e1.hex_a2.Thm_Formalism_BasicNotions_DGamMink_fact
import Theorems.hex_d3.hex_a6.Thm_Formalism_BasicNotions_Idx_factStepBz
import Theorems.hex_27.hex_0c.Thm_Formalism_BasicNotions_Rows_factAjConj
import Theorems.hex_ee.hex_0c.Thm_Formalism_BasicNotions_Rows_factBuDetermined
import Theorems.hex_3a.hex_55.Thm_Formalism_BasicNotions_Rows_factDleDall
import Theorems.hex_76.hex_bc.Thm_Formalism_BasicNotions_Rows_factKaBlocks
import Theorems.hex_33.hex_a8.Thm_Formalism_BasicNotions_Rows_factLamPNonneg
import Theorems.hex_bf.hex_39.Thm_Formalism_BasicNotions_Rows_factQZ
import Theorems.hex_1a.hex_db.Thm_Formalism_BasicNotions_Rows_factShimRange
import Theorems.hex_fe.hex_00.Thm_Formalism_BasicNotions_Rows_factZeMu0
import Theorems.hex_d2.hex_ef.Thm_Formalism_BasicNotions_anisotropicLine_indep_of_member
import Theorems.hex_e8.hex_53.Thm_Formalism_BasicNotions_baseSpace_posDef
import Theorems.hex_d8.hex_fd.Thm_Formalism_BasicNotions_bridge_KD_succ_holds
import Theorems.hex_e2.hex_81.Thm_Formalism_BasicNotions_bridge_autL_not_column_holds
import Theorems.hex_90.hex_fd.Thm_Formalism_BasicNotions_bridge_ccb_dual_holds
import Theorems.hex_40.hex_15.Thm_Formalism_BasicNotions_bridge_ccb_integral_holds
import Theorems.hex_1d.hex_86.Thm_Formalism_BasicNotions_bridge_ccb_unit_holds
import Theorems.hex_34.hex_12.Thm_Formalism_BasicNotions_bridge_cols_conj_holds
import Theorems.hex_9f.hex_d1.Thm_Formalism_BasicNotions_bridge_dual_mu_holds
import Theorems.hex_6e.hex_04.Thm_Formalism_BasicNotions_bridge_hD_holds
import Theorems.hex_da.hex_45.Thm_Formalism_BasicNotions_bridge_hc_rho_holds
import Theorems.hex_96.hex_46.Thm_Formalism_BasicNotions_bridge_hn_mu_holds
import Theorems.hex_50.hex_fd.Thm_Formalism_BasicNotions_bridge_iota_holds
import Theorems.hex_88.hex_45.Thm_Formalism_BasicNotions_bridge_normFock_extremal_holds
import Theorems.hex_18.hex_5f.Thm_Formalism_BasicNotions_bridge_round_square_holds
import Theorems.hex_84.hex_15.Thm_Formalism_BasicNotions_bridge_sigRank_holds
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_28.hex_f9.Thm_Formalism_BasicNotions_bridge_thl_index_holds
import Theorems.hex_3f.hex_3b.Thm_Formalism_BasicNotions_bridge_unit_rule_holds
import Theorems.hex_c3.hex_6c.Thm_Formalism_BasicNotions_factBuUnique
import Theorems.hex_de.hex_ab.Thm_Formalism_BasicNotions_factCardPsi
import Theorems.hex_63.hex_39.Thm_Formalism_BasicNotions_factClassFrob
import Theorems.hex_74.hex_f7.Thm_Formalism_BasicNotions_factDelDualNabla_of
import Theorems.hex_99.hex_d5.Thm_Formalism_BasicNotions_factDuLe
import Theorems.hex_17.hex_7c.Thm_Formalism_BasicNotions_factEInt
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean
import Theorems.hex_10.hex_92.Thm_Formalism_BasicNotions_factFrobGeom
import Theorems.hex_cc.hex_fc.Thm_Formalism_BasicNotions_factGaussRam
import Theorems.hex_c1.hex_30.Thm_Formalism_BasicNotions_factHCMono
import Theorems.hex_e4.hex_e5.Thm_Formalism_BasicNotions_factHHcc
import Theorems.hex_7a.hex_c8.Thm_Formalism_BasicNotions_factIota
import Theorems.hex_43.hex_17.Thm_Formalism_BasicNotions_factLpF
import Theorems.hex_d1.hex_93.Thm_Formalism_BasicNotions_factMMUnimodular
import Theorems.hex_5d.hex_93.Thm_Formalism_BasicNotions_factNEven
import Theorems.hex_ab.hex_4e.Thm_Formalism_BasicNotions_factNStep
import Theorems.hex_63.hex_41.Thm_Formalism_BasicNotions_factNV
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_70.hex_01.Thm_Formalism_BasicNotions_factNc
import Theorems.hex_2e.hex_f3.Thm_Formalism_BasicNotions_factNormFockUnitary
import Theorems.hex_f3.hex_d1.Thm_Formalism_BasicNotions_factPlaces
import Theorems.hex_64.hex_cd.Thm_Formalism_BasicNotions_factPrincipalDatum_of
import Theorems.hex_c0.hex_94.Thm_Formalism_BasicNotions_factPsiCardViaTau
import Theorems.hex_7d.hex_cb.Thm_Formalism_BasicNotions_factROdd
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_db.hex_da.Thm_Formalism_BasicNotions_factSDivSharp
import Theorems.hex_1e.hex_32.Thm_Formalism_BasicNotions_factSInt
import Theorems.hex_7d.hex_a0.Thm_Formalism_BasicNotions_factSShift
import Theorems.hex_44.hex_ce.Thm_Formalism_BasicNotions_factSigW
import Theorems.hex_50.hex_be.Thm_Formalism_BasicNotions_factSigYD
import Theorems.hex_2e.hex_4f.Thm_Formalism_BasicNotions_factSigYDceil
import Theorems.hex_da.hex_bf.Thm_Formalism_BasicNotions_factSigmaCount
import Theorems.hex_74.hex_95.Thm_Formalism_BasicNotions_factSqActMul
import Theorems.hex_10.hex_fe.Thm_Formalism_BasicNotions_factSqHighestWeight
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_29.hex_5b.Thm_Formalism_BasicNotions_factTopsThick
import Theorems.hex_81.hex_34.Thm_Formalism_BasicNotions_factUnitNormalisation
import Theorems.hex_70.hex_ff.Thm_Formalism_BasicNotions_factUnitRuleAgree
import Theorems.hex_d1.hex_8e.Thm_Formalism_BasicNotions_factVSig
import Theorems.hex_60.hex_c8.Thm_Formalism_BasicNotions_factWG
import Theorems.hex_ca.hex_3e.Thm_Formalism_BasicNotions_factWmDef
import Theorems.hex_4d.hex_2d.Thm_Formalism_BasicNotions_factWmPosDef
import Theorems.hex_92.hex_63.Thm_Formalism_BasicNotions_factWtInt
import Theorems.hex_39.hex_41.Thm_Formalism_BasicNotions_factWtPos
import Theorems.hex_b0.hex_12.Thm_Formalism_BasicNotions_factWtZero
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm
import Theorems.hex_9b.hex_b9.Thm_Formalism_BasicNotions_factXmDef
import Theorems.hex_fc.hex_4d.Thm_Formalism_BasicNotions_factYm
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_12.hex_3f.Thm_Formalism_BasicNotions_posPl_mul_period
import Theorems.hex_34.hex_32.Thm_Formalism_BasicNotions_rankBound_monotone_in_dimension
import Theorems.hex_05.hex_b9.Thm_Formalism_BasicNotions_rank_base_space
import Theorems.hex_a4.hex_85.Thm_Formalism_BasicNotions_signature_base_space
import Theorems.hex_86.hex_4f.Thm_Formalism_BasicNotions_signature_base_space_graded
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_4f.hex_68.Thm_Formalism_HC_Frame_iota_bijective
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4d.hex_f8.Thm_Formalism_L2_Col_bridge_lidx_det_holds
import Theorems.hex_f5.hex_d4.Thm_Formalism_L2_DIV_weylEqDualNabla
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__bridge_unit_rule_holds_169e1c751cc8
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
import Theorems.hex_ad.hex_61.Thm_lp_lower_bound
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
namespace Formalism.BasicNotions
open Formalism.MainNotions.G
open scoped BigOperators
theorem posPl_bijective (D : D7) (p e : ℕ) : Function.Bijective (fun z => posPl D p z e) := by
  have hinj : Function.Injective (fun z => posPl D p z e) := by
    intro z z' h
    have h' := congrArg (fun y => posPl D p y (nP D p * e - e)) h
    simp only [posPl_add] at h'
    have he : e + (nP D p * e - e) = nP D p * e := by
      have : e ≤ nP D p * e := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero (NeZero.ne _))
      omega
    rwa [he, posPl_mul_period, posPl_mul_period] at h'
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩
theorem tauPl_bij (D : D7) : Function.Bijective (tauPl D) := by
  have hI := D.R.toFrame.iota_bijective.1
  have hP := factPlaces D.R.toFrame
  constructor
  · rintro ⟨β, t⟩ ⟨β', t'⟩ h
    have h1 : plGG D (β, t) = plGG D (β', t') := congrArg Subtype.val (D.eTau.symm.injective h)
    cases β <;> cases β'
    · have h2 : D.R.tau1 t = D.R.tau1 t' := h1
      rw [hI (Prod.ext_iff.1 h2).2]
    · exact absurd (show D.R.tau1 t = D.R.tau2 t' from h1) (hP.2 t t')
    · exact absurd (show D.R.tau1 t' = D.R.tau2 t from h1.symm) (hP.2 t' t)
    · have h2 : D.R.tau2 t = D.R.tau2 t' := h1
      rw [hI (Prod.ext_iff.1 h2).2]
  · intro τ
    rcases (hP.1 _).1 (D.eTau τ).2 with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨(false, t), (Equiv.symm_apply_eq _).2 (Subtype.ext ht.symm)⟩
    · exact ⟨(true, t), (Equiv.symm_apply_eq _).2 (Subtype.ext ht.symm)⟩
theorem lpF_ge_sum (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ) (hl : 2 ≤ l) (hD : ∀ s, 0 ≤ Ds s) :
    (∑ s, Ds s) / ((l : ℝ) ^ 2 - 1) ≤ lpF l d Ds :=
  lp_lower_bound l d Ds hl hD
theorem fInertGe (D : D7) : FInertGe D := by
  intro j _ p hp _ hw
  have hk : 0 ≤ (D.R.k : ℝ) - 1 := by
    have h := D.R.m_add_three_le_k
    have h1 : (1 : ℝ) ≤ (D.R.k : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.R.k)
    linarith
  have hwP : ∀ z, 0 ≤ wPl D j z := fun z => hw _
  unfold FInert
  split_ifs with h
  · exact le_rfl
  · have hn : (0 : ℝ) < (nP D p : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [le_div_iff₀ hn]
    have h1 : ∀ z, (∑ s : ZMod (nP D p), ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val)) / ((p : ℝ) ^ 2 - 1) ≤
        FOrb D j p z :=
      fun z => lpF_ge_sum p (nP D p) _ hp.two_le (fun s => mul_nonneg hk (hwP _))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z _ => h1 z)
    have h2 : ∀ s : ZMod (nP D p), ∑ z : Bool × HH D, ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val) =
        ∑ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ := fun s => by
      rw [(posPl_bijective D p s.val).sum_comp (fun z => ((D.R.k : ℝ) - 1) * wPl D j z)]
      exact (tauPl_bij D).sum_comp (fun τ => ((D.R.k : ℝ) - 1) * wj D j τ)
    have h3 : ∑ z : Bool × HH D, ∑ s : ZMod (nP D p), ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val) =
        (nP D p : ℝ) * ∑ τ : D.what₂.Tau, ((D.R.k : ℝ) - 1) * wj D j τ := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.sum_div, h3]
    ring
theorem factDelDualNabla : FactDelDualNabla := factDelDualNabla_of Formalism.L2.DIV.weylEqDualNabla
section Check
example : bridge_cols_conj := bridge_cols_conj_holds
example : FactSigYDceil := factSigYDceil
example : FactBuUnique := factBuUnique
example : FactPsiCardViaTau := factPsiCardViaTau
example : AnisotropicLineIndepOfMember := anisotropicLine_indep_of_member
example : FactUnitRuleAgree := factUnitRuleAgree
example : bridge_ccb_unit := bridge_ccb_unit_holds
example : bridge_ccb_integral := bridge_ccb_integral_holds
example : bridge_unit_rule := bridge_unit_rule_holds
example : FactUnitNormalisation := factUnitNormalisation
example : bridge_hn_mu := bridge_hn_mu_holds
example : bridge_dual_mu := bridge_dual_mu_holds
example : bridge_ccb_dual := bridge_ccb_dual_holds
example : RankBoundMonotoneInDimension := rankBound_monotone_in_dimension
example : FactHHcc := factHHcc
example : FactNc := factNc
example : FactNatW := factNatW
example : bridge_round_square := bridge_round_square_holds
example : FactSqActMul := factSqActMul
example : FactSqStable := factSqStable
example : FactSqHighestWeight := factSqHighestWeight
example : bridge_normFock_extremal := bridge_normFock_extremal_holds
example : FactNormFockUnitary := factNormFockUnitary
example : FactDelDualNabla := factDelDualNabla
example : bridge_hc_rho := bridge_hc_rho_holds
example : FactIota := factIota
example : bridge_iota := bridge_iota_holds
example : bridge_star := bridge_star_holds
example : FactCardPsi := factCardPsi
example : FactEmb := factEmb
example : FactPlaces := factPlaces
example : FactTopsThick := factTopsThick
example : FactRd := factRd
example : FactMMUnimodular := factMMUnimodular
example : FactClassFrob := factClassFrob
example : FactFrobGeom := factFrobGeom
example : bridge_lidx_det := Formalism.L2.Col.bridge_lidx_det_holds
example : FactWtPos := factWtPos
example : FactWtZero := factWtZero
example : FactWtInt := factWtInt
example : bridge_KD_succ := bridge_KD_succ_holds
example : bridge_thl_index := bridge_thl_index_holds
example : FactSDivSharp := factSDivSharp
example : FactEInt := factEInt
example : FactDuLe := factDuLe
example : FactGaussRam := factGaussRam
example : bridge_autL_not_column := bridge_autL_not_column_holds
example : FactEtaMean := factEtaMean
example : FactLpF := factLpF
example : Rows.FactKaBlocks := Rows.factKaBlocks
example : Rows.FactShimRange := Rows.factShimRange
example : Rows.FactQZ := Rows.factQZ
example : Rows.FactBuDetermined := Rows.factBuDetermined
example : Rows.FactLamPNonneg := Rows.factLamPNonneg
example : Rows.FactDleDall := Rows.factDleDall
example : Rows.FactZeMu0 := Rows.factZeMu0
example : Rows.FactAjConj := Rows.factAjConj
example : Spaces.bridge_hD := bridge_hD_holds
example : Spaces.bridge_sigRank := bridge_sigRank_holds
example : RankBaseSpaceEq := rank_base_space
example : SignatureBaseSpaceSum := signature_base_space
example : FactSigW := factSigW
example : SignatureBaseMiddleEq := signature_base_space_graded
example : FactWmDef := factWmDef
example : FactXm := factXm
example : FactYm := factYm
example : FactNStep := factNStep
example : FactNEven := factNEven
example : FactROdd := factROdd
example : FactSigmaCount := factSigmaCount
example : FactSShift := factSShift
example : FactWG := factWG
example : FactSInt := factSInt
example : FactNV := factNV
example : FactHCMono := factHCMono
example (R : Ranks) : FactSigYD R := factSigYD R
example (R : Ranks) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] :
    BaseSpacePosDef R F E := baseSpace_posDef R F
example (R : Ranks) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] :
    FactXmDef R F E := factXmDef R F
example (R : Ranks) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] :
    FactVSig R F E := factVSig R F
example (R : Ranks) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] :
    FactWmPosDef R F E := factWmPosDef R F E
example (D : D7) (X : DivX D) : Idx.FactStepBz X := Idx.factStepBz X
example (D : D7) : FInertGe D := fInertGe D
example (h1 : DiffKPrincipal) (h2 : CcNorm) : FactPrincipalDatum := factPrincipalDatum_of h1 h2
example (D : D7) (h : DGamMink D) (hD : DGamDef D) : FactDGam D 12 := DGamMink.fact h hD
end Check
end Formalism.BasicNotions
end


