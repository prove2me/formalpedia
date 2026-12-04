-- Prove2me | solution 1 for GlobalTheory.ClassScalarValue.exists_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:00.143569+00:00
-- url     : https://prove2.me/submissions/8d910b09-7f78-48a8-88e7-f61b31d35c61

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuationStatement
import Definitions.hex_d9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisorStatement
import Definitions.hex_7b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicCharacterEqProdUnramifiedValueZpowStatement
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Theorems.hex_60.hex_d3.Thm_GlobalTheory_ClassScalarValue_cP_cP
import Theorems.hex_63.hex_d6.Thm_GlobalTheory_ClassScalarValue_val_mul_val
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_ClassScalarValue_mem_hLat
import Theorems.hex_c8.hex_2b.Thm_GlobalTheory_ClassScalarValue_onId_eq
import Theorems.hex_58.hex_62.Thm_GlobalTheory_ClassScalarValue_det_supp
import Theorems.hex_14.hex_db.Thm_GlobalTheory_ClassScalarValue_det_unitary
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_82.hex_f3.Thm_GlobalTheory_CharLocProd_val_algebraMap
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5c.hex_7a.Thm_GlobalTheory_IdemSupport_cA_incA
import Theorems.hex_40.hex_89.Thm_GlobalTheory_IdemSupport_cO_cO
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_73.hex_df.Thm_GlobalTheory_PlaceIdem_exists_isPlIdem
import Theorems.hex_29.hex_55.Thm_GlobalTheory_T_exists_numeratorIdeal_of_antiInvariant_divisor
import Theorems.hex_9c.hex_53.Thm_GlobalTheory_T_idelicCharacter_eq_prod_unramifiedValue_zpow
import Theorems.hex_b9.hex_1c.Thm_GlobalTheory_T_mem_span_detSet_iff_adelicLattice_valuation
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_T_placeIdempotent_components_conj_valuation
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open GlobalTheory GlobalTheory.ClassScalarValue
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.Pj GlobalTheory.IdemSupport
open scoped TensorProduct Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.ClassScalarValue
theorem _root_.solution (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = stdLat D.host.E V.rank) (h : GA D V)
    (e : AE D) (P : Finset (HeightOneSpectrum (𝓞 D.host.E))) (y : (AE D)ˣ) (he : Formalism.IndefR.Datum.IsIdemSum e P)
    (hs : SuppAt e V h) (hy : IsDetAt e V h y) (b : ℕ) (hb : ∀ Q ∈ P, (b : 𝓞 D.host.E) ∉ Q.asIdeal)
    (c : (AE D)ˣ →* Circle) (χ : HChar D.host.E) (hc : ChrEq c χ)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), (b : 𝓞 D.host.E) ∉ Q.asIdeal → χ.UnrAt Q)
    (hr : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), cP Q ≠ Q → ∀ k, χ.resFin (Q.under (𝓞 D.host.F)) k = 1) :
    ∃ cc : Ideal (𝓞 D.host.E), cc ≠ ⊥ ∧ cc ⊔ cc.map (cO D : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤ ∧
      cc ⊔ Ideal.span {(b : 𝓞 D.host.E)} = ⊤ ∧
      Submodule.span (𝓞 D.host.E) (detSet (Bridge.hLat V (FWT.fin V h))) *
        idlE (cc.map (cO D : 𝓞 D.host.E →+* 𝓞 D.host.E)) = idlE cc ∧
      ((c y : Circle) : ℂ) = ((χ.onId (cc : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : ℂˣ) : ℂ) := by
  classical
  obtain ⟨ι, h1, h2, h3⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  have h4 := GlobalTheory.PlaceIdem.exists_isPlIdem D ι h1 h2 h3
  obtain ⟨hid, hcj⟩ := GlobalTheory.T.placeIdempotent_components_conj_valuation D ι h1 h2 h4
  obtain ⟨ev, hev⟩ : ∃ ev : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), AE D →+* Q.adicCompletion D.host.E,
      ∀ Q z, ev Q z = ι (finPart D z) Q :=
    ⟨fun Q => ((GlobalTheory.CharLocProd.evalAt Q).comp ι.toRingHom).comp (finPart D), fun _ _ => rfl⟩
  simp only [← hev] at hid hcj
  obtain ⟨⟨es, hes, hsum⟩, horth⟩ := he
  have e0 : infPart D e = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun Q hQ => (hid _ _ (hes Q hQ)).1
  have e1 : ∀ Q ∈ P, ev Q e = 1 := fun Q hQ => by
    rw [hsum, map_sum, Finset.sum_eq_single Q (fun Q' h' hne => (hid _ _ (hes Q' h')).2.2 Q hne.symm)
      (fun h' => absurd hQ h'), (hid _ _ (hes Q hQ)).2.1]
  have e2 : ∀ Q, Q ∉ P → ev Q e = 0 := fun Q hQ => by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun Q' h' => (hid _ _ (hes Q' h')).2.2 Q fun hh => hQ (hh ▸ h')
  have hP : ∀ Q ∈ P, cP Q ∉ P := fun Q hQ hQ' => by
    have a := congrArg (ev (cP Q)) horth
    rw [map_mul, e1 _ hQ', one_mul, map_zero] at a
    have a' := hcj e Q
    rw [a, e1 Q hQ, map_zero, map_one] at a'
    exact zero_ne_one a'
  obtain ⟨d, hd⟩ : ∃ d, d = (Formalism.L2.Theta.mt V h).det := ⟨_, rfl⟩
  have d1 : ∀ Q, Q ∉ P → cP Q ∉ P → ev Q d = 1 := fun Q hQ hQ' => by
    rw [hd]
    refine det_supp (ev Q) hs ?_
    have a := hcj e (cP Q)
    rw [e2 _ hQ', map_zero, cP_cP, map_eq_zero] at a
    rw [map_add, e2 Q hQ, a, add_zero]
  have d2 : ∀ Q, Valued.v (ev Q d) * Valued.v (ev (cP Q) d) = 1 := fun Q => by
    rw [← hcj, ← map_mul, ← map_mul, hd, det_unitary V hg h, map_one, map_one]
  have d3 : ∀ Q, Valued.v (ev Q d) ≠ 0 := fun Q => left_ne_zero_of_mul_eq_one (d2 Q)
  obtain ⟨δ, hδ⟩ : ∃ δ : HeightOneSpectrum (𝓞 D.host.E) → ℤ, ∀ Q, Valued.v (ev Q d) = WithZero.exp (-δ Q) :=
    ⟨fun Q => -WithZero.log (Valued.v (ev Q d)), fun Q => by rw [neg_neg, WithZero.exp_log (d3 Q)]⟩
  have δ0 : ∀ Q, Q ∉ P → cP Q ∉ P → δ Q = 0 := fun Q hQ hQ' => by
    have a := hδ Q
    rw [d1 Q hQ hQ', map_one, ← WithZero.exp_zero, WithZero.exp_inj] at a
    omega
  have δ1 : ∀ Q, δ (cP Q) = -δ Q := fun Q => by
    have a := d2 Q
    rw [hδ, hδ, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at a
    omega
  have hbc : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), (b : 𝓞 D.host.E) ∈ (cP Q).asIdeal ↔ (b : 𝓞 D.host.E) ∈ Q.asIdeal :=
    fun Q => by rw [mem_cP, map_natCast]
  have hfin : (Function.support δ).Finite := by
    refine (P ∪ P.image cP).finite_toSet.subset fun Q hQ => ?_
    by_contra hn
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hn
    exact hQ (δ0 Q hn.1 fun h => hn.2 (Finset.mem_image.2 ⟨_, h, cP_cP Q⟩))
  obtain ⟨cc, c0, c1, c2, c3, c4⟩ := GlobalTheory.T.exists_numeratorIdeal_of_antiInvariant_divisor D.host.E (cO D) cP cO_cO mem_cP δ hfin δ1
  refine ⟨cc, c0, c1, c3 _ fun Q hQ hm => ?_, c4 _ fun x => ?_, ?_⟩
  · exact hQ (δ0 Q (fun h' => hb Q h' hm) fun h' => hb _ h' ((hbc Q).2 hm))
  · rw [GlobalTheory.T.mem_span_detSet_iff_adelicLattice_valuation D.host.E _ _ _ (mem_hLat ι h1 h2 V hL (FWT.fin V h)) x]
    refine forall_congr' fun Q => ?_
    rw [← hδ, hev, hd]
    have a : ι (finPart D (Formalism.L2.Theta.mt V h).det) =
        (Matrix.GeneralLinearGroup.map ι.toRingHom (FWT.fin V h).1).1.det :=
      RingHom.map_det (ι.toRingHom.comp (finPart D)) _
    rw [a]
  · have hv : ∀ (k : D.host.E) (Q : HeightOneSpectrum (𝓞 D.host.E)),
        (cP Q).valuation D.host.E (star k) = Q.valuation D.host.E k := fun k Q => by
      have a : ∀ (Q : HeightOneSpectrum (𝓞 D.host.E)) (k : D.host.E),
          Valued.v (ev Q (incA D k)) = Q.valuation D.host.E k := fun Q k => by
        rw [hev]
        exact (congrArg (fun w : FiniteAdeleRing (𝓞 D.host.E) D.host.E => Valued.v (w Q)) (h1 k)).trans
          (GlobalTheory.CharLocProd.val_algebraMap Q k)
      rw [← a, ← a Q, ← hcj _ Q, cA_incA]
    have hy' : (y : AE D) = e * d + (1 - e) := hd ▸ hy
    rw [onId_eq χ _ δ c2 P hP δ0 δ1 fun Q hQ => val_mul_val hv χ (fun a => hP Q hQ (a.symm ▸ hQ))
      (hr Q fun a => hP Q hQ (a.symm ▸ hQ)) (hu Q (hb Q hQ)) (hu _ fun a => hb Q hQ ((hbc Q).1 a))]
    refine GlobalTheory.T.idelicCharacter_eq_prod_unramifiedValue_zpow D ι h1 h2 h4 c χ hc y ?_ P δ (fun Q hQ => ⟨hu Q (hb Q hQ), ?_⟩) fun Q hQ => ?_
    · rw [hy', RingHom.map_add, RingHom.map_mul, RingHom.map_sub, e0, RingHom.map_one, zero_mul, zero_add, sub_zero]
    · rw [← hev, ← hδ, hy', RingHom.map_add, RingHom.map_mul, RingHom.map_sub, e1 Q hQ, RingHom.map_one, one_mul, sub_self,
        add_zero]
    · rw [← hev, hy', RingHom.map_add, RingHom.map_mul, RingHom.map_sub, e2 Q hQ, RingHom.map_one, zero_mul, zero_add,
        sub_zero]
end GlobalTheory.ClassScalarValue
