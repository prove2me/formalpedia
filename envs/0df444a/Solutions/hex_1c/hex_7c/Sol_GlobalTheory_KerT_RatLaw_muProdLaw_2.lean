-- Prove2me | solution 2 for GlobalTheory.KerT.RatLaw.muProdLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:58.847485+00:00
-- url     : https://prove2.me/submissions/1b01ff7f-de4d-4b9b-aca1-0c3e07ac5c94

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubstStatement
import Definitions.hex_04.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOneStatement
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValuesStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Theorems.hex_52.hex_38.Thm_GlobalTheory_KerT_RatLaw_locK_eq_zpow
import Theorems.hex_74.hex_a6.Thm_GlobalTheory_KerT_RatLaw_ordDet_gmap
import Theorems.hex_d6.hex_5f.Thm_GlobalTheory_KerT_RatLaw_xi_tame
import Theorems.hex_42.hex_75.Thm_GlobalTheory_KerT_RatLaw_muAtT_eq
import Theorems.hex_22.hex_42.Thm_GlobalTheory_KerT_RatLaw_unr_off
import Theorems.hex_b5.hex_c3.Thm_GlobalTheory_KerT_RatLaw_inf_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_db.hex_b5.Thm_Formalism_L2_Host_HChar_resFin_mul
import Theorems.hex_be.hex_a4.Thm_Formalism_L2_Host_HChar_resInf_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_79.hex_33.Thm_GlobalTheory_Mem_Chr_Determ_inf_eq_one
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_Mem_Chr_HChar_resFin_mul
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_resInf_mul
import Theorems.hex_80.hex_76.Thm_GlobalTheory_Mem_Col2_ChiFacLaw_star_det_mul
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_Mem_Col2_JetEx_FinAlg_union
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_94.hex_21.Thm_GlobalTheory_Mem_ReadTwist_trivOn
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_NormOneUnit_exists_quot
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_NormOneUnit_inf_eq_one
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_a2.hex_fc.Thm_GlobalTheory_OrdDetConj_ordDet_conj_finite
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_T_heckeChar_productFormula_normOne
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_T_tame_character_values_eq_heckeChar_local_values
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaMove_Full_inf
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.RatLaw
open Formalism.L2.Host (HChar ordF)
open GlobalTheory.CharVal (valuation_conjP)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ₀ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
namespace GlobalTheory.KerT.RatLaw
theorem _root_.solution (hD : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (hsel : IsSel X sel) (u : Pr.Word) (hT : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S)
    (ht : Ch.Tied σ₀ e m0 eta) (hc : MuqTieG (Pr := Pr) (R := R) sel mu cst σ₀ m0) (j : Fin R.m) (ez : X.Tau → ℤ)
    (hez : ∀ τ, e j τ = ez τ) (n : ℕ) :
    MuProdLaw n sel (rowSG Pr sel mu) (mUof Ch mu j.1) (muAtT Ch sel mu cst j.1) ez := by
  classical
  intro γ N fr hN
  have hX := hD.ok
  have hs := GlobalTheory.NormOneUnit.exists_star_ne hX
  have hu := GlobalTheory.NormOneUnit.under_eq_iff hX.star_F hX.rankE hs
  have hμ := ht.mu0 j
  obtain ⟨ξ, hξ⟩ := GlobalTheory.Mem.ReadEx.exists_reads σ₀ (mu : Chr X.F X.E X.K) mu.2.1.1.1.1.1 mu.2.1.1.1.1.2
  set z : X.Eˣ := LinearEquiv.det γ.1 with hz
  obtain ⟨x, hx⟩ := GlobalTheory.NormOneUnit.exists_quot hs (z := (z : X.E))
    (by rw [mul_comm]; exact GlobalTheory.Mem.Col2.ChiFacLaw.star_det_mul γ)
  have nc : ∀ P ∈ rowSG Pr sel mu, conjPrime₂ P ∉ rowSG Pr sel mu := fun P hP h =>
    (GlobalTheory.ThetaMove.BadPrimes.bad_primes X Pr sel S mu u hX hPr hsel hT hg P (Finset.mem_union_right _ hP)).1
      (Finset.mem_union_right _ h)
  have hsel' : ∀ v, (sel v).under (𝓞 X.F) = v := fun v => HeightOneSpectrum.ext (hsel v)
  let B : HeightOneSpectrum (𝓞 X.F) → Prop := fun v => ∃ P ∈ rowSG Pr sel mu, P.asIdeal.under (𝓞 X.F) = v.asIdeal
  have unr : ∀ P : HeightOneSpectrum (𝓞 X.E), ¬ B (P.under (𝓞 X.F)) → (m0 j * ξ).UnrAt P := fun P h y hy => by
    rw [HChar.loc_mul, hμ.unr P (unr_off hX hPr hsel hξ h).1 y hy, (unr_off hX hPr hsel hξ h).2 y hy, one_mul]
  let rep : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E) := fun v => if h : B v then h.choose else sel v
  have rep_mem : ∀ P ∈ rowSG Pr sel mu, rep (P.under (𝓞 X.F)) = P := fun P hP => by
    have h : B (P.under (𝓞 X.F)) := ⟨P, hP, rfl⟩
    simp only [rep, dif_pos h]
    exact ((hu P _).1 (HeightOneSpectrum.ext h.choose_spec.2)).resolve_right fun e => nc P hP (e ▸ h.choose_spec.1)
  have hfin : {P : HeightOneSpectrum (𝓞 X.E) | P.valuation X.E (x : X.E) ≠ 1}.Finite := by
    refine ((HeightOneSpectrum.Support.finite (𝓞 X.E) (x : X.E)).union
      (HeightOneSpectrum.Support.finite (𝓞 X.E) (x : X.E)⁻¹)).subset fun P hP => ?_
    rcases lt_or_gt_of_ne hP with h | h
    · right
      change 1 < P.valuation X.E (x : X.E)⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ (zero_lt_iff.2 (by simp))).2 h
    · exact Or.inl h
  set V : Finset (HeightOneSpectrum (𝓞 X.F)) := (rowSG Pr sel mu ∪ hfin.toFinset).image fun P => P.under (𝓞 X.F) with hV
  have vB : ∀ v, B v → v ∈ V := fun v ⟨P, hP, e⟩ =>
    Finset.mem_image.2 ⟨P, Finset.mem_union_left _ hP, HeightOneSpectrum.ext e⟩
  have vx : ∀ P : HeightOneSpectrum (𝓞 X.E), P.under (𝓞 X.F) ∉ V → P.valuation X.E (x : X.E) = 1 := fun P hP =>
    by_contra fun hn => hP (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (hfin.mem_toFinset.2 hn)))
  have ξtriv := GlobalTheory.Mem.ReadTwist.trivOn hξ mu.2.1.1.2
  have key := GlobalTheory.T.heckeChar_productFormula_normOne X.F X.E (m0 j * ξ) rep V x z hX.star_F hX.rankE hs hD.unram
    ⟨fun v k => by rw [HChar.resFin_mul, hμ.triv.1, ξtriv.1, one_mul], fun v k => by
      rw [HChar.resInf_mul, hμ.triv.2, ξtriv.2, one_mul]⟩
    (fun P y h1 h2 => by rw [HChar.loc_mul, hμ.tame P y h1 h2, xi_tame hξ P y h1 h2, one_mul])
    (fun P hP => unr P fun ⟨Q, hQ, e⟩ => by
      have e' : Q = P := ((hu P Q).1 (HeightOneSpectrum.ext e)).elim id fun e => e.trans hP
      subst e'
      exact nc Q hQ (hP.symm ▸ hQ))
    (fun v => by
      by_cases h : B v
      · simp only [rep, dif_pos h]
        exact HeightOneSpectrum.ext h.choose_spec.2
      · simp only [rep, dif_neg h, hsel'])
    hx fun P hP => ⟨unr P fun h => hP (vB _ h), vx P hP⟩
  rw [HChar.inf_mul, GlobalTheory.NormOneUnit.inf_eq_one hξ, mul_one] at key
  have hinf := inf_eq hX (ez := ez) (by simpa only [hez] using hμ.inf) hx
  have off : muOff sel (rowSG Pr sel mu) (mUof Ch mu j.1) (gmap γ.1 N) =
      (∏ v ∈ V, if B v then 1 else ((mUof Ch mu j.1 (sel v) ^ ordE (sel v) (z : X.E) : X.Kˣ) : X.K)) *
        muOff sel (rowSG Pr sel mu) (mUof Ch mu j.1) N := by
    have s1 : (Function.mulSupport fun v =>
        if B v then 1 else ((mUof Ch mu j.1 (sel v) ^ ordE (sel v) (z : X.E) : X.Kˣ) : X.K)) ⊆ V := fun v hv => by
      by_contra hn
      apply hv
      have h1 := congrArg ((sel v).valuation X.E) hx
      rw [map_mul, ← valuation_conjP, vx _ (by rwa [hsel']), vx _ (by rwa [(hu _ _).2 (Or.inr rfl), hsel']), mul_one] at h1
      simp [ordE, ← h1]
    have s2 : (Function.mulSupport fun v =>
        if B v then 1 else ((mUof Ch mu j.1 (sel v) ^ ordDet (sel v) N : X.Kˣ) : X.K)).Finite := by
      refine ((GlobalTheory.OrdDetConj.ordDet_conj_finite X.E n N hN).2.image fun P => P.under (𝓞 X.F)).subset fun v hv => ?_
      refine ⟨sel v, fun h0 => hv ?_, hsel' v⟩
      simp [h0]
    rw [← finprod_eq_prod_of_mulSupport_subset _ s1, muOff, muOff, ← finprod_mul_distrib (V.finite_toSet.subset s1) s2]
    refine finprod_congr fun v => ?_
    by_cases h : B v
    · rw [if_pos h, if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, if_neg h, ordDet_gmap _ _ hN, zpow_add, Units.val_mul]
  have at1 : ∀ P : rowSG Pr sel mu, muAtT Ch sel mu cst j.1 P ((LinearEquiv.det (γ.1 * fr P) : X.Eˣ) : X.E) =
      muAtT Ch sel mu cst j.1 P (z : X.E) * muAtT Ch sel mu cst j.1 P ((LinearEquiv.det (fr P) : X.Eˣ) : X.E) := fun P => by
    apply σ₀.injective
    rw [map_mul σ₀, muAtT_eq hX hPr hsel u hT hg ht hc hξ, muAtT_eq hX hPr hsel u hT hg ht hc hξ,
      muAtT_eq hX hPr hsel u hT hg ht hc hξ, map_mul, map_mul, mul_inv, Units.val_mul]
  have fin : (∏ v ∈ V, if B v then 1 else ((mUof Ch mu j.1 (sel v) ^ ordE (sel v) (z : X.E) : X.Kˣ) : X.K)) *
      ∏ P : rowSG Pr sel mu, muAtT Ch sel mu cst j.1 P (z : X.E) = ∏ τ, X.emb τ (z : X.E) ^ (-ez τ) := by
    apply σ₀.injective
    have a1 : σ₀ (∏ P : rowSG Pr sel mu, muAtT Ch sel mu cst j.1 P (z : X.E)) =
        ∏ v ∈ V, if B v then ((((m0 j * ξ).locK (rep v) z)⁻¹ : ℂˣ) : ℂ) else 1 := by
      rw [map_prod, Finset.prod_congr rfl fun P _ => muAtT_eq hX hPr hsel u hT hg ht hc hξ j P z,
        Finset.prod_coe_sort (rowSG Pr sel mu) fun P => ((((m0 j * ξ).locK P z)⁻¹ : ℂˣ) : ℂ), ← Finset.prod_filter]
      refine Finset.prod_nbij' (fun P => P.under (𝓞 X.F)) rep (fun P hP => ?_) (fun v hv => ?_) rep_mem (fun v hv => ?_)
        fun P hP => by rw [rep_mem P hP]
      · exact Finset.mem_filter.2 ⟨vB _ ⟨P, hP, rfl⟩, P, hP, rfl⟩
      · have h := (Finset.mem_filter.1 hv).2
        simp only [rep, dif_pos h]
        exact h.choose_spec.1
      · have h := (Finset.mem_filter.1 hv).2
        simp only [rep, dif_pos h]
        exact HeightOneSpectrum.ext h.choose_spec.2
    rw [map_mul, a1, map_prod, ← Finset.prod_mul_distrib, ← hinf, eq_inv_of_mul_eq_one_left key, ← Finset.prod_inv_distrib,
      Units.coe_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : B v
    · rw [if_pos h, if_pos h, map_one, one_mul]
    · have h' : ¬ B ((sel v).under (𝓞 X.F)) := by rwa [hsel']
      have o := unr_off hX hPr hsel hξ h'
      simp only [rep, dif_neg h, if_neg h]
      rw [mul_one, locK_eq_zpow (unr _ h'), Units.val_zpow_eq_zpow_val, map_zpow₀, mUof, dif_pos j.2, Units.val_mul, map_mul,
        Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, ht.muVal j _ o.1,
        (GlobalTheory.T.tame_character_values_eq_heckeChar_local_values X.F X.E X.K σ₀ _ ξ hξ (xi_tame hξ) _).1 o.2, HChar.val_mul, Units.val_inv_eq_inv_val,
        Units.val_zpow_eq_zpow_val, Units.val_mul, ← mul_inv, inv_zpow]
  rw [muInvDet, muInvDet, off, Finset.prod_congr rfl fun P _ => at1 P, Finset.prod_mul_distrib, ← fin]
  ring
end GlobalTheory.KerT.RatLaw
