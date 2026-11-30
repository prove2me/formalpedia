-- Prove2me | solution 1 for GlobalTheory.KerStd.IntegralSeriesSubstitution.orbitIdentity_all_of_integralClass_hostLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:09:45.731254+00:00
-- url     : https://prove2.me/submissions/7389d8c3-8597-495a-b876-72fec2dbf60d

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KappaIntegralOfCalculation
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_cd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicPairAdditiveCoordsLinearFormsStatement
import Definitions.hex_a0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExpFactorAllOrbitsEqProdOrbitsStatement
import Definitions.hex_a1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitIdentityAllOfIntegralClassHostLog
import Theorems.hex_45.hex_a5.Thm_GlobalTheory_KerStd_IntegralSeriesSubstitution_orb_bijective
import Theorems.hex_dd.hex_e8.Thm_GlobalTheory_KerStd_IntegralSeriesSubstitution_subst_entLog_orb
import Theorems.hex_df.hex_94.Thm_GlobalTheory_KerStd_IntegralSeriesSubstitution_integral_subst_X_of_injective
import Theorems.hex_cd.hex_db.Thm_GlobalTheory_KerStd_IntegralSeriesSubstitution_sumE_reindex
import Theorems.hex_bc.hex_e0.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_linSub_idM
import Theorems.hex_df.hex_4a.Thm_Formalism_DworkPowerSeriesWeights_generalized_log_inverse
import Theorems.hex_58.hex_3c.Thm_Formalism_DworkPowerSeriesWeights_logarithm_weight_comparison
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Th1_D_BiextensionSums_linSub_idM
import Theorems.hex_c2.hex_de.Thm_Formalism_L2_Th1_D_TwoPlaceCoordinateLemmas_two
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_8a.hex_78.Thm_Formalism_L2_Th1_E_Tor_cc_log
import Theorems.hex_47.hex_63.Thm_Formalism_L2_Th1_E_TransW_Sim_refl
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_ae.hex_43.Thm_Formalism_L2_Th1_Top_CalcC_proof
import Theorems.hex_ed.hex_69.Thm_Formalism_L2_Th1_Top_HypShape_of
import Theorems.hex_b2.hex_f5.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_cc_jetLogG
import Theorems.hex_4e.hex_c4.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_constant_coeff_zero_of_vanishing_alt
import Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetLogG_eq_entLog
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_c8.Thm_GlobalTheory_KerStd_HostLog_iff_phSum
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_KerStd_HypPair_symm
import Theorems.hex_0d.hex_8f.Thm_GlobalTheory_KerStd_bHyps_of_beStd
import Theorems.hex_8c.hex_49.Thm_GlobalTheory_T_expFactor_allOrbits_eq_prod_orbits
import Theorems.hex_68.hex_a1.Thm_GlobalTheory_T_orbitPlaces_thetaSeries_subst_orbMap_eq
import Theorems.hex_9a.hex_48.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_subst_mvExp__fa9db9cd36a6
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
import Theorems.hex_d9.hex_a9.Thm_PI_OrbJet_AU_cc_log
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.IntegralSeriesSubstitution
open MvPowerSeries
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
namespace GlobalTheory.KerStd.IntegralSeriesSubstitution
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (g2 g3 s2 ε : MaximalUnramifiedExtension p) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension p)), CurveData p g2 g3 s2 ε σ F → OrbitPlaces.OrbOK D p → ∀ (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p) (ζ : MaximalUnramifiedExtension p), BeData p (nP D p) σ F (cob F (phFF p g2 g3 s2 ε)) om oms ζ → ∀ (R : Finset (OrbitPlaces.Pl D)), OrbitPlaces.IsReps D p R → ∀ (N N' r : ℕ) (f f' : (R × Fin (nP D p / 2)) × Fin N × Fin N' → Fin r → MaximalUnramifiedExtension p), HypPair σ f f' → ∀ (Θ : MvPowerSeries (Fin r) ℂ_[p]), HostLog p g2 g3 s2 ε Θ → ∀ (ep : ℂ_[p]) (Th : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]), (MvPowerSeries.subst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' => (MvPowerSeries.C ep * MvPowerSeries.X v : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) Th : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]) = MvPowerSeries.subst (hypZ D p σ om oms R f f') Θ → OrbitPlaces.ThetaExpansionAllPlaces D p R ep (fun _ => -1) (fun _ => beOf p (nP D p) σ (cob F (phFF p g2 g3 s2 ε)) om oms ζ) Th := by
  intro D p _ g2 g3 s2 ε σ F hC hO om oms ζ hB R hR N N' r f f' hH Θ hΘ ep Th hTh
  obtain ⟨h5, hg2, hg3, hε, hth, hσ, hF, hN⟩ := hC
  have hBd := hB
  obtain ⟨-, -, hF1, hF2, hOw, hTr, hζ⟩ := hB
  have hI := (HostLog.iff_phSum p g2 g3 s2 ε Θ).1 hΘ
  obtain ⟨U0, Φ, hU0, hΦ0, hsim, hEq⟩ := Formalism.L2.Th1.Top.HypShape_of Formalism.L2.Th1.Top.CalcC_proof p h5 g2 g3 ε s2
    hg2 hg3 hε hth σ hσ F hF hN N N' (R × Fin (nP D p / 2)) (Fin r) f f' hH _ hI

  let M := Fintype.card R * N
  let eA : Fin M ≃ R × Fin N :=
    finProdFinEquiv.symm.trans ((Fintype.equivFin R).symm.prodCongr (Equiv.refl _))
  let rv : Bool × (R × Fin (nP D p / 2)) × Fin N × Fin N' → Bool × Fin (nP D p / 2) × Fin M × Fin N' :=
    fun x => (x.1, x.2.1.2, eA.symm (x.2.1.1, x.2.2.1), x.2.2.2)
  have hrv : Function.Injective rv := by
    rintro ⟨c, ⟨a1, k⟩, a2, b⟩ ⟨c', ⟨a1', k'⟩, a2', b'⟩ h
    simp only [rv, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h3' := congrArg eA h3
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h3'
    rw [h1, h2, h3'.1, h3'.2, h4]
  let ρs : Bool × (R × Fin (nP D p / 2)) × Fin N × Fin N' → MvPowerSeries (Bool × Fin (nP D p / 2) × Fin M × Fin N') ℂ_[p] :=
    fun x => X (rv x)
  have hρs : HasSubst ρs := hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  have hU0' : Integral (subst ρs U0) := integral_subst_X_of_injective rv hrv hU0
  have hΦ0' : constantCoeff (subst ρs Φ) = 0 :=
    constantCoeff_subst_eq_zero hρs (fun x => constantCoeff_X _) hΦ0
  have hsE := sumE_reindex (ι := Fin (nP D p / 2)) (N' := N') eA (map (MaximalUnramifiedExtension p).subtype (cob F (phFF p g2 g3 s2 ε)))
  have hρe : ρs = fun x : Bool × (R × Fin (nP D p / 2)) × Fin N × Fin N' =>
      (X (x.1, x.2.1.2, eA.symm (x.2.1.1, x.2.2.1), x.2.2.2) : MvPowerSeries (Bool × Fin (nP D p / 2) × Fin M × Fin N') ℂ_[p]) := rfl
  rw [← hρe] at hsE
  have hsim' : Formalism.InvariantFactorPaths.G7.Simeq (subst ρs Φ)
      (Formalism.L2.Th1.D.sumE (ι := Fin (nP D p / 2)) (N0 := M) (N1 := N') (map (MaximalUnramifiedExtension p).subtype (cob F (phFF p g2 g3 s2 ε)))) := by
    rw [← hsE]
    refine ⟨?_, ?_⟩
    · rw [← subst_sub hρs]
      exact constantCoeff_subst_eq_zero hρs (fun x => constantCoeff_X _) hsim.1
    · rw [← subst_sub hρs, ← Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.subst_mvExp' hρs hsim.1]
      exact integral_subst_X_of_injective rv hrv hsim.2
  obtain ⟨U, hU, hUeq⟩ := Formalism.L2.Th1.D.b0 (MaximalUnramifiedExtension p) ℂ_[p] p (nP D p) M N' σ (MaximalUnramifiedExtension p).subtype hσ (fun a => rfl)
    hO.two hO.even F hF _ hF1 hF2 (Fin (nP D p / 2)) om oms hOw hTr ζ hζ (subst ρs U0) (subst ρs Φ) hU0' hΦ0' hsim'

  obtain ⟨g, hg0, hg1, hg2⟩ := Formalism.DworkPowerSeriesWeights.generalized_log_inverse.{0, 0} ℂ_[p] p (Fact.out)
    (ZV (nP D p) M N') (fun y => (y.1 - 2, y.2.1, y.2.2))
  have hent := (Formalism.DworkPowerSeriesWeights.logarithm_weight_comparison.{0} ℂ_[p] p (nP D p) M N').2.1
  have hgE : ∀ y, subst g (entLog (K := ℂ_[p]) p y) = X y := fun y => by rw [hent]; exact hg1 y
  have hfun : entLog (K := ℂ_[p]) (d := nP D p) (N0 := M) (N1 := N') p =
      Formalism.DworkPowerSeriesWeights.genLog p (fun y : ZV (nP D p) M N' => (y.1 - 2, y.2.1, y.2.2)) := funext hent
  have hEg : ∀ y, subst (entLog (K := ℂ_[p]) (d := nP D p) (N0 := M) (N1 := N') p) (g y) = X y := fun y => by
    rw [hfun]; exact hg2 y
  have hZ := hUeq g hg0 hgE
  have hR1 : mvExp (-subst ρs Φ) * subst ρs U0 = subst ρs (Formalism.L2.Th1.Top.inHyp p f f'
      (subst (fun i : Fin r => (Formalism.InvariantFactorPaths.G7.at1 i (Formalism.InvariantFactorPaths.G7.lgF ℂ_[p] p) : MvPowerSeries (Fin r) ℂ_[p])) Θ)) := by
    rw [hEq, subst_mul hρs, Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.subst_mvExp' hρs (by rw [map_neg, hΦ0, neg_zero]),
      Formalism.L2.Th1.D.BiextensionSums.subst_neg' hρs]

  let πv : ZV (nP D p) M N' → OrbitPlaces.Pl D × Fin N × Fin N' :=
    fun y => (OrbitPlaces.orbMap D p (eA y.2.1).1 y.1, (eA y.2.1).2, y.2.2)
  have hπv : Function.Injective πv := by
    rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
    simp only [πv, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hb := (orb_bijective D p R hR).1 (a₁ := ((eA a).1, s)) (a₂ := ((eA a').1, s')) h1
    simp only [Prod.mk.injEq] at hb
    have ha : eA a = eA a' := Prod.ext hb.1 h2
    rw [hb.2, eA.injective ha, h3]
  let πs : ZV (nP D p) M N' → MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p] := fun y => X (πv y)
  have hπs : HasSubst πs := hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  have hbe0 : constantCoeff (beOf p (nP D p) σ (cob F (phFF p g2 g3 s2 ε)) om oms ζ) = 0 :=
    Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.constant_coeff_zero_of_vanishing_alt p (nP D p) (GlobalTheory.KerStd.bHyps_of_beStd p (nP D p) _ h5 hO.two hO.even
      ⟨σ, F, _, om, oms, ζ, hBd, rfl⟩).2.2.1
  have hπe : πs = fun y : ZV (nP D p) M N' =>
      (X (OrbitPlaces.orbMap D p (eA y.2.1).1 y.1, (eA y.2.1).2, y.2.2) : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]) := rfl
  have hc := GlobalTheory.T.orbitPlaces_thetaSeries_subst_orbMap_eq D p h5 σ om oms R eA f f' Θ
  rw [← hρe, ← hπe] at hc
  have hA := congrArg (subst πs) hZ
  rw [hR1, hc] at hA
  rw [Formalism.DworkPowerSeriesWeights.thetaZ, subst_mul hπs] at hA
  have hlin : subst (Formalism.DworkPowerSeriesWeights.linSub Formalism.DworkPowerSeriesWeights.idM) (subst g U) = subst g U := by
    have : (Formalism.DworkPowerSeriesWeights.linSub Formalism.DworkPowerSeriesWeights.idM : ZV (nP D p) M N' → MvPowerSeries (ZV (nP D p) M N') ℂ_[p]) = X :=
      funext fun x => Formalism.DworkPowerSeriesWeights.OrbMul.linSub_idM x
    rw [this, subst_self]; rfl
  rw [hlin, subst_comp_subst_apply hgs hπs] at hA
  have hexp := GlobalTheory.T.expFactor_allOrbits_eq_prod_orbits D p R (N' := N') eA (beOf p (nP D p) σ (cob F (phFF p g2 g3 s2 ε)) om oms ζ) hbe0
  rw [← hπe] at hexp
  rw [show (MvPowerSeries.map (MaximalUnramifiedExtension p).subtype (Formalism.L2.Th1.D.beMean p σ (cob F (phFF p g2 g3 s2 ε)) om oms ζ)) =
    beOf p (nP D p) σ (cob F (phFF p g2 g3 s2 ε)) om oms ζ from rfl] at hA
  rw [hexp] at hA

  have hlog : HasSubst (OrbitPlaces.logPl D p (β := Fin N × Fin N')) :=
    hasSubst_of_constantCoeff_zero (PI.OrbJet.AU.cc_log D p)
  refine ⟨subst πs U, integral_subst_X_of_injective πv hπv hU, ?_⟩
  have hCX : HasSubst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' =>
      (C ep * X v : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun v => by simp
  have h1 : subst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' => C ep * OrbitPlaces.logPl D p v) Th =
      subst (OrbitPlaces.logPl D p (β := Fin N × Fin N')) (subst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' =>
        (C ep * X v : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) Th) := by
    rw [subst_comp_subst_apply hCX hlog]
    congr 1
    funext v
    rw [subst_mul hlog, subst_C, subst_X hlog]
  rw [h1, hTh, hA, subst_mul hlog]
  congr 1
  have hπg : HasSubst (fun y => subst πs (g y)) :=
    hasSubst_of_constantCoeff_zero fun y => constantCoeff_subst_eq_zero hπs (fun x => constantCoeff_X _) (hg0 y)
  rw [subst_comp_subst_apply hπg hlog]
  congr 1
  funext y
  have hlgE : HasSubst (entLog (K := ℂ_[p]) (d := nP D p) (N0 := M) (N1 := N') p) := by
    exact hasSubst_of_constantCoeff_zero fun v => by
      rw [← Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog]
      exact Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.cc_jetLogG p (nP D p) v
  rw [subst_comp_subst_apply hπs hlog]
  have e : (fun y' => subst (OrbitPlaces.logPl D p (β := Fin N × Fin N')) (πs y')) =
      fun y' => subst πs (entLog (K := ℂ_[p]) p y') := by
    funext y'
    rw [subst_X hlog]
    exact (subst_entLog_orb D p (N' := N') (fun a => ((eA a).1, (eA a).2)) y').symm
  rw [e, ← subst_comp_subst_apply hlgE hπs, hEg, subst_X hπs]
end GlobalTheory.KerStd.IntegralSeriesSubstitution
