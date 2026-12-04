-- Prove2me | solution 1 for GlobalTheory.SphJet.of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:53.061327+00:00
-- url     : https://prove2.me/submissions/049a2dee-bab0-439c-a462-38e565c35f89

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_42.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitary
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNilStatement
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeriesStatement
import Definitions.hex_11.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJetsStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetFormsStatement
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalenceStatement
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeRootArrayHighestVectorCoeffEqZeroStatement
import Definitions.hex_45.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderKStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivLeadingMinorPowerProductStrictUpperEqZeroStatement
import Definitions.hex_93.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerFderivKAveragedMinorOperatorIntegralStatement
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHolomorphicLowestKTypeComplexifiedStatement
import Definitions.hex_07.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAveragedMinorOperatorExpPosBoundAnalyticStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Theorems.hex_c0.hex_cf.Thm_GlobalTheory_SphJet_core
import Theorems.hex_10.hex_58.Thm_GlobalTheory_SphJet_actM_unitOp
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_SphJet_glRel_unitOp
import Theorems.hex_37.hex_0e.Thm_GlobalTheory_SphJet_kStable_iff
import Theorems.hex_e9.hex_38.Thm_GlobalTheory_SphJet_kHighest_iff
import Theorems.hex_9e.hex_3e.Thm_GlobalTheory_SphJet_int_of_isWtOn
import Theorems.hex_bb.hex_96.Thm_GlobalTheory_SphJet_reindex_exp
import Theorems.hex_0d.hex_98.Thm_GlobalTheory_SphJet_inG_iff
import Theorems.hex_bb.hex_31.Thm_GlobalTheory_SphJet_reindex_mem_noncompactPart
import Theorems.hex_98.hex_14.Thm_GlobalTheory_SphJet_sub_rho_int
import Theorems.hex_71.hex_9e.Thm_GlobalTheory_SphJet_exists_blockOrd_std
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_SphJet_exists_isHW
import Theorems.hex_24.hex_9b.Thm_GlobalTheory_SphJet_not_below
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3a.hex_97.Thm_Formalism_REAL_compact_span_compact_stable
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_fa.hex_96.Thm_Formalism_REAL_kDecomp
import Theorems.hex_36.hex_5a.Thm_Formalism_REAL_kIrr
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_42.hex_35.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainstLinear_apply
import Theorems.hex_47.hex_11.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainst_apply
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_RealPar_BlockOrd_posC_iff
import Theorems.hex_76.hex_72.Thm_GlobalTheory_RealPar_BlockOrd_sameBlock_iff
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_RealPar_CoverURep_urep_irred
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_RealPar_DerivedAdjoint_derived_adjoint
import Theorems.hex_26.hex_84.Thm_GlobalTheory_RealPar_DerivedAdjoint_inner_map
import Theorems.hex_5a.hex_38.Thm_GlobalTheory_RealPar_HwGen_hw_generated
import Theorems.hex_6f.hex_4e.Thm_GlobalTheory_RealPar_KStabLie_Jm_eq
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_RealPar_KStabLie_isKC_iff
import Theorems.hex_c5.hex_f0.Thm_GlobalTheory_RealPar_KStabLie_mem_Kset
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_RealPar_KStabLie_smul_mem_upq
import Theorems.hex_bb.hex_8a.Thm_GlobalTheory_RealPar_TorusWt_isWtOn_iff
import Theorems.hex_30.hex_70.Thm_GlobalTheory_RealPar_blattner_eq
import Theorems.hex_f1.hex_58.Thm_GlobalTheory_RealPar_comap_kstable
import Theorems.hex_d5.hex_57.Thm_GlobalTheory_RealPar_exists_blockPar
import Theorems.hex_15.hex_ec.Thm_GlobalTheory_RealPar_exists_factors
import Theorems.hex_29.hex_5d.Thm_GlobalTheory_RealPar_isKStableOn_of_kStable
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_RealPar_mem_hwSub
import Theorems.hex_68.hex_75.Thm_GlobalTheory_RealPar_root_apply
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_08.hex_76.Thm_P2M_Formalism_REAL_mem_kSpan_self__eef759b81251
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
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainstLinear_apply
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainst_apply
attribute [local simp] GlobalTheory.SphJet.formOf_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.SphJet
open Matrix Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.MainNotions.S GlobalTheory.RealPar
open scoped InnerProductSpace ComplexOrder
variable {p q n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}
variable {T : GrpData p q}
namespace GlobalTheory.SphJet
theorem _root_.solution (R : DSRep T) (hker : ∀ x, T.cov x = 1 → R.U.π x = 1) {lam : Ix p q → ℚ} (hl : IsParam lam)
    (h1 : Module.finrank ℂ (hwSub R.HK.act (blattner lam)) = 1)
    (hc : ∀ (μ : Ix p q → ℚ) v, IsHW R.HK.act μ v →
      ∃ m : Ix p q → Ix p q → ℕ, (∀ a b, m a b ≠ 0 → lam b < lam a) ∧
        ∀ c, μ c = blattner lam c +
          ∑ a, ∑ b, (m a b : ℚ) * ((if c = a then 1 else 0) - (if c = b then 1 else 0)))
    {h : ℝ} (hh : GapGe lam h) (hg : GapGe lam (2 * (p + q : ℕ) + 1)) {Y : Mat p q} (hY : Y ∈ pR p q)
    {x : R.U.H} (hx : x ∈ isoVec R (blattner lam)) :
    0 ≤ ⟪x, R.U.π (T.expt Y) x⟫_ℂ ∧ ∀ k ∈ T.Kset, ∀ y ∈ isoVec R (blattner lam),
      ‖⟪y, R.U.π (k * T.expt Y) x⟫_ℂ‖ ≤
        Real.exp (-(h / 8) * min (hsNorm Y ^ 2) (hsNorm Y / Real.sqrt (2 * (min p q : ℕ)))) * ‖x‖ * ‖y‖ := by
  classical
  obtain ⟨u₀, hu₀, hs₀⟩ := exists_isHW h1
  have inj : ∀ {v : R.HK.V}, v ≠ 0 → R.ι v ≠ 0 := fun h h0 => h (R.ι_inj (by rw [h0, map_zero]))
  have wint : ∀ {n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}, BlockOrd e ε → ∀ (μ : Fin n → ℝ) (v : R.HK.V),
      v ≠ 0 → (∀ a, R.HK.act (Eab a a) v = ((μ (e a) : ℝ) : ℂ) • v) → ∀ i, ∃ m : ℤ, μ i = m := by
    intro n e ε hb μ v hv hw
    obtain ⟨σ, hσ⟩ := exists_factors R.U e hker
    exact int_of_isWtOn (CoverURep.urep_irred p q n e ε T R σ hb hσ).1.1.1 (inj hv)
      ((TorusWt.isWtOn_iff p q n e ε T R σ hb hσ μ v).2 hw)
  have hi : ∀ a, ∃ m : ℤ, lam a - (((p + q : ℕ) : ℚ) - 1) / 2 = m := fun a => by
    obtain ⟨m, hm⟩ := wint (exists_blockOrd_std p q) (fun i => (blattner lam (finSumFinEquiv.symm i) : ℝ)) u₀ hu₀.1
      (fun a => by simpa using ((mem_hwSub _ _ _).1 hu₀.2).1 a) (finSumFinEquiv a)
    rw [Equiv.symm_apply_apply] at hm
    exact sub_rho_int hl.1 a (m := m) (by exact_mod_cast hm)
  obtain ⟨P, e, hsig, hb, hP⟩ := exists_blockPar hl hi
  have hle : ∀ a, (lam a : ℝ) = P.lam (e a) := fun a => by rw [hP]; exact ratEntry_cast P (e a)
  have hΛ : ∀ a, (blattner lam a : ℝ) = Formalism.QuantumDeterminants.lowK P.sgn P.lam (e a) := blattner_eq P hb hle
  obtain ⟨σ, hσ⟩ := exists_factors R.U e hker
  have hU := (CoverURep.urep_irred p q _ e _ T R σ hb hσ).1
  have gap : ∀ h : ℝ, GapGe lam h → Formalism.QuantumDeterminants.GapAtLeast P.sgn P.lam h := fun h hh i j hij => by
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    have := hh a b (by rwa [hb.sameBlock_iff])
    rwa [Rat.cast_sub, hle, hle] at this
  have hexp : ∀ X ∈ upq p q, R.U.π (T.expt X) = σ (NormedSpace.exp (Matrix.reindex e e X)) := fun X hX => by
    rw [hσ, T.expt_cov X hX, reindex_exp]
  letI : NormedAddCommGroup R.HK.V := NormedAddCommGroup.induced _ _ R.ι R.ι_inj
  letI : InnerProductSpace ℂ R.HK.V := InnerProductSpace.induced R.ι
  let ι : R.HK.V →ₗᵢ[ℂ] R.U.H := ⟨R.ι, fun _ => rfl⟩
  set E := unitOp e R.HK.act with hE
  have hder : DerTie P.sgn σ E ι := by
    intro X hX v
    obtain ⟨X, rfl⟩ := (Matrix.reindex e e).surjective X
    have hX' := (inG_iff hb X).1 hX
    rw [hE, actM_unitOp]
    have := R.der X hX' v
    simp only [hexp _ (KStabLie.smul_mem_upq hX' _)] at this
    exact this
  have hG : Formalism.REAL.GlRel E := glRel_unitOp R.HK.lie
  have hUn : Formalism.REAL.IsUnitary P.sgn E := by
    intro i j x y
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    have h2 := DerivedAdjoint.derived_adjoint p q T R.U R.HK R.ι R.der (Eab a b) x y
    have h3 : adjZ (Eab a b) = ((Formalism.REAL.sgn P.sgn (e a) (e b) : ℝ) : ℂ) • Eab b a := by
      rw [adjZ, KStabLie.Jm_eq, Eab, Matrix.conjTranspose_single]
      ext c d
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hcd : b = c ∧ a = d
      · obtain ⟨rfl, rfl⟩ := hcd
        cases a <;> cases b <;> simp [Formalism.REAL.sgn, hb.1, hb.2.1, Eab]
      · simp [Eab, Matrix.single_apply, hcd]
    rw [h3, map_smul, LinearMap.smul_apply, map_smul, inner_smul_right] at h2
    simp only [hE, unitOp, Equiv.symm_apply_apply]
    exact h2
  set u : R.HK.V := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀ with hu
  have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.2 hu₀.1
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul]; simp [hn0]
  have huw : IsHW R.HK.act (blattner lam) u :=
    ⟨fun h0 => by simp [h0] at hu1, Submodule.smul_mem _ _ hu₀.2⟩
  have hhi := (kHighest_iff hb R.HK.act hΛ u).2 huw.2
  have hks := (kStable_iff hb R.HK.act _).2 (Formalism.REAL.compact_span_compact_stable P.sgn E u)
  have hmin : ∀ W : Submodule ℂ R.HK.V, u ∈ W → KStable R.HK.act W → Formalism.REAL.kSpan P.sgn E u ≤ W :=
    fun W a b => sInf_le ⟨a, (kStable_iff hb _ _).1 b⟩
  have hfin : FiniteDimensional ℂ (Formalism.REAL.kSpan P.sgn E u) := by
    obtain ⟨W, a, b, c⟩ := R.HK.kfin u
    exact Submodule.finiteDimensional_of_le (hmin W b c)
  have kr := Formalism.REAL.glRel_kRel P.sgn E hG
  have ku := Formalism.REAL.isUnitary_kUnit P.sgn E hUn
  have hwt : IsWtOn (Formalism.REAL.Kset P.sgn) σ (Formalism.QuantumDeterminants.lowK P.sgn P.lam) (R.ι u) :=
    (TorusWt.isWtOn_iff p q _ e _ T R σ hb hσ _ u).2 fun a => by
      simpa [← hΛ] using ((mem_hwSub _ _ _).1 huw.2).1 a
  have hK : IsKTypeOf P.sgn σ (Formalism.QuantumDeterminants.lowK P.sgn P.lam) ((Formalism.REAL.kSpan P.sgn E u).map R.ι) := by
    refine ⟨inferInstance, isKStableOn_of_kStable p q _ e _ T R σ hb hσ _ hfin hks, fun S' a b => ?_,
      ⟨R.ι u, ⟨u, Formalism.REAL.mem_kSpan_self' _ _ _, rfl⟩, inj huw.1, hwt⟩, ?_⟩
    · obtain ⟨-, a1, a2⟩ := comap_kstable R hb hσ (Submodule.finiteDimensional_of_le a) b
      rcases Formalism.REAL.kIrr _ _ P.sgn E _ u hfin kr ku hhi (S'.comap R.ι)
        ((Submodule.comap_mono a).trans (Submodule.comap_map_eq_of_injective R.ι_inj _).le)
        ((kStable_iff hb _ _).1 a2) with h0 | h0
      · left; rw [← a1, h0, Submodule.map_bot]
      · right; rw [← a1, h0]
    · obtain ⟨W0, c1, c2, -, c4⟩ := HwGen.hw_generated p q R.HK.V R.HK.act R.HK.lie _ u huw
      rintro ν _ ⟨w, hw, rfl⟩ hw0 hwt
      obtain ⟨c, d1, d2⟩ := c4 (fun a => ν (e a)) w (hmin W0 c1 c2 hw) (fun h0 => hw0 (by rw [h0, map_zero]))
        ((TorusWt.isWtOn_iff p q _ e _ T R σ hb hσ _ w).1 hwt)
      refine ⟨fun i j => c (e.symm i) (e.symm j), fun i j hij => by simpa using (hb.posC_iff _ _).1 (d1 _ _ hij), ?_⟩
      funext i
      obtain ⟨x, rfl⟩ := e.surjective i
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hΛ, d2]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply, root_apply]
  have hlow : ∀ i j, i < j → P.sgn i ≠ P.sgn j → ∀ x, Formalism.REAL.KHighest P.sgn E
      (Formalism.QuantumDeterminants.lowK P.sgn P.lam - Formalism.REAL.root i j) x → x = 0 := by
    intro i j hij _ x hx
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    by_contra h0
    obtain ⟨m, m1, m2⟩ := hc (fun c => blattner lam c - ((if c = a then 1 else 0) - (if c = b then 1 else 0))) x
      ⟨h0, (kHighest_iff hb _ (fun c => by
        rw [Pi.sub_apply, root_apply, ← hΛ]; split_ifs <;> simp) x).1 hx⟩
    refine not_below (a := a) (b := b) ?_ m1 fun c => by linarith [m2 c]
    have := P.hc.1 hij
    rw [← hle, ← hle] at this
    exact_mod_cast this
  have hiso : ∀ x ∈ isoVec R (blattner lam), x ∈ (Formalism.REAL.kSpan P.sgn E u).map R.ι := by
    rintro _ ⟨v, ⟨W, a, b, c, d⟩, rfl⟩
    refine ⟨v, ?_, rfl⟩
    obtain ⟨m, x, μ, f1, -, f2⟩ := Formalism.REAL.kDecomp _ _ P.sgn E W a kr ku ((kStable_iff hb _ _).1 c)
    rw [← f2] at b
    refine (iSup_le fun i => ?_ : _ ≤ Formalism.REAL.kSpan P.sgn E u) b
    obtain ⟨g1, g2, g3⟩ := f1 i
    choose z hz using wint hb (μ i) (x i) g2 fun a => by simpa [hE, unitOp] using g3.1 (e a)
    have g4 := (kHighest_iff hb R.HK.act (ν := fun a => (z (e a) : ℚ)) (fun a => by simp [hz]) _).1 g3
    rw [d _ _ g1 ⟨g2, g4⟩] at g4
    obtain ⟨c, hc⟩ := hs₀ _ g4
    refine sInf_le ⟨?_, Formalism.REAL.compact_span_compact_stable P.sgn E u⟩
    have : x i = (c * (‖u₀‖ : ℝ)) • u := by
      rw [hu, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn0, ← hc]; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Formalism.REAL.mem_kSpan_self' _ _ _)
  obtain ⟨r1, r2⟩ := core (ι := ι) P.hc (gap h hh) (gap _ hg) hU hder hG hUn hu1 hhi hfin hK hwt hlow
    (reindex_mem_noncompactPart hb hY) (hiso x hx)
  rw [← hexp Y hY.1] at r1 r2
  refine ⟨r1, fun k hk y hy => ?_⟩
  have hk' := Formalism.REAL.Kset_star _ (KStabLie.mem_Kset hb T hk)
  have hk2 : R.U.π k⁻¹ y ∈ (Formalism.REAL.kSpan P.sgn E u).map R.ι := by
    have hki : k⁻¹ ∈ T.Kset := by
      have h3 : Commute ((T.cov k : GL (Ix p q) ℂ) : Mat p q) (Jm p q) := (KStabLie.isKC_iff _).1 hk
      change IsKC _
      rw [KStabLie.isKC_iff, map_inv]
      exact h3.units_inv_left
    rw [hσ]
    exact hK.2.1 _ (KStabLie.mem_Kset hb T hki) y (hiso y hy)
  have r3 := r2 _ hk2
  rw [R.U.isom, ← DerivedAdjoint.inner_map T R.U k, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, ← ContinuousLinearMap.mul_apply, ← map_mul, ContinuousLinearMap.one_apply] at r3
  have e1 : GlobalTheory.Count.rkR P.sgn = min p q := congrArg₂ min hsig.1 hsig.2
  have e2 : Real.sqrt (Formalism.REAL.hs (Matrix.reindex e e Y)) = hsNorm Y := by
    unfold Formalism.REAL.hs hsNorm
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    simp
  rwa [e1, e2] at r3
end GlobalTheory.SphJet
