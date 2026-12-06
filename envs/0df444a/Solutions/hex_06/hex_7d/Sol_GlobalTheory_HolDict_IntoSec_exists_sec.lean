-- Prove2me | solution 1 for GlobalTheory.HolDict.IntoSec.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:25.672852+00:00
-- url     : https://prove2.me/submissions/e97db382-19d2-4cf4-8034-8976f9edfb63

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_af.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionOfBoundedHolomorphicForm
import Theorems.hex_d2.hex_cb.Thm_GlobalTheory_HolDict_IntoSec_orth_det
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_HolDict_IntoSec_uh_det
import Theorems.hex_a8.hex_31.Thm_GlobalTheory_HolDict_IntoSec_uh_mul
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_HolDict_IntoSec_uh_inv
import Theorems.hex_e5.hex_07.Thm_GlobalTheory_HolDict_IntoSec_upT_one
import Theorems.hex_6c.hex_3f.Thm_GlobalTheory_HolDict_IntoSec_exists_twist
import Theorems.hex_77.hex_48.Thm_GlobalTheory_HolDict_IntoSec_exists_decomp
import Theorems.hex_74.hex_4e.Thm_GlobalTheory_HolDict_IntoSec_lact_mul
import Theorems.hex_28.hex_7f.Thm_GlobalTheory_HolDict_IntoSec_archM_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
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
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.IntoSec
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.HolDict.IntoSec
theorem _root_.solution (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S)
    (w : D.what₂.Tau → Fin V.rank → ℤ) (Comp : Type) (X : Comp → Data D.host.E V.rank)
    (la : ∀ k, Wt (X k).Ψ V.rank) (dict : GA D V → Σ k, Frame (X k).Ψ V.rank) (mu : GA D V → ℂ) (c : Comp → ℂ)
    (Kf : Subgroup (GA D V)) (hM : HolShape M) (hG : GoodDict θ M w rfl X la dict mu c Kf) (φ : GA D V → ℂ)
    (hφ : HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) φ) (k : Comp) :
    ∃ P : Frame (X k).Ψ V.rank → ℂ, (∀ x ∉ (X k).dom, P x = 0) ∧ (X k).IsSec (la k) P ∧
      ∀ g x, dict g = ⟨k, x⟩ → c k * mu g * P x = φ g := by
  classical
  obtain ⟨th, -, -, -, ⟨x0, hx0, -⟩, hdom, -, hlast⟩ := hG.unif
  obtain ⟨h, hh⟩ := (hx0 k).2
  obtain rfl : (dict h).1 = k := by rw [hh]
  clear hh hx0 x0
  obtain ⟨ε, hε, hεd, hεΓ⟩ := GlobalTheory.HolDict.FdDom.dom_iff_frDoms D θ V S M w V.rank rfl Comp X la dict mu c Kf hM hG (dict h).1
  obtain ⟨L, hL, -, -, hUG, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hG.inf
  have h₀ : ∀ ρ, OrthFr (gramAt D V ρ) (nNeg (M.ε ρ)) (x0Mat M ρ) :=
    fun ρ => ((GlobalTheory.HolDict.ModelRep.model_rep D V S M ρ).2.2.2 hM).1
  have hH : ∀ ρ, (gramAt D V ρ).det ≠ 0 := fun ρ => (orth_det (h₀ ρ)).2
  obtain ⟨-, -, hst, hx0d⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable _ _ (gramAt D V) (fun ρ => nNeg (M.ε ρ))
    (x0Mat M) h₀
  obtain ⟨hmul, hnorm, hrat, -⟩ := hG.muUnit
  obtain ⟨e, hmue, hwe⟩ := hG.wt
  obtain ⟨γ, hγ, -, hbase⟩ := hG.base.2.2 h
  obtain ⟨f, ⟨P', hP', hfP⟩, hf⟩ := hφ.hol h
  set A : D.what₂.Tau → Mt V.rank := fun ρ => archM V (θ ρ) (γ * h) with hAdef
  have hA : A ∈ UG (gramAt D V) := hUG (γ * h)
  have hAd : ∀ ρ, (A ρ).det ≠ 0 := fun ρ => uh_det (hH ρ) (hA ρ)
  obtain ⟨Q, hQ, hQP⟩ := exists_twist (gramAt D V) (fun ρ => nNeg (M.ε ρ)) (x0Mat M) h₀ w e P' hP' A hA
  have hmu0 : ∀ g, mu g ≠ 0 := fun g h0 => by simpa [h0] using hnorm g
  let T : Frame (X (dict h).1).Ψ V.rank → (D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) := fun x ρ => x (ε ρ)
  have hT : ∀ x, x ∈ (X (dict h).1).dom ↔ T x ∈ frDoms (gramAt D V) (fun ρ => nNeg (M.ε ρ)) := hεd
  have hTinj : ∀ x y, T x = T y → x = y := by
    intro x y hxy
    funext τ
    obtain ⟨ρ, rfl⟩ := ε.surjective τ
    exact congrFun hxy ρ
  have hTl : ∀ δ x ρ, T (lact δ x) ρ =
      ((δ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D ρ) * Matrix.of (T x ρ) : Mt V.rank) := by
    intro δ x ρ
    rw [← hε ρ]
    rfl
  have hΓ : ∀ δ ∈ (X (dict h).1).Γ, (fun ρ => (δ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D ρ)) ∈
      UG (gramAt D V) := fun δ hδ ρ => hεΓ δ hδ ρ

  have hunit : ∀ u ∈ UG (gramAt D V), ∀ x, (T x = fun ρ => (A ρ * u ρ * x0Mat M ρ : Mt V.rank)) →
      (∃ γ' ∈ (X (dict h).1).Γ, dict (h * L u) = ⟨(dict h).1, lact γ' x⟩) ∧
        mu (h * L u) * Q (T x) = mu h * φ (h * L u) := by
    intro u hu x hx
    obtain ⟨hLu, hLa⟩ := hL u hu
    constructor
    · obtain ⟨γ', hγ', y, hy, hy'⟩ := hbase (L u) hLu
      refine ⟨γ', hγ', ?_⟩
      rw [hy, hTinj x y]
      rw [hx]
      funext ρ
      have := hy' ρ (ε ρ) (hε ρ)
      rw [archM_mul, hLa] at this
      exact this.symm
    · rw [hf _ hLu, hfP _ (hUG _), hmul, hmue _ hLu, hx, mul_assoc]
      simp only [hLa]
      rw [hQP u hu]
  have hsame : ∀ g g' x, ∀ δ ∈ (X (dict h).1).Γ, dict g = ⟨(dict h).1, x⟩ → dict g' = ⟨(dict h).1, lact δ x⟩ →
      φ g' = φ g ∧ mu g' = mu g := by
    intro g g' x δ hδ hg hg'
    have key : ∀ p : Σ k, Frame (X k).Ψ V.rank, p = ⟨(dict h).1, x⟩ →
        ∃ γ' ∈ (X p.1).Γ, dict g' = ⟨p.1, lact γ' p.2⟩ := by
      rintro p rfl
      exact ⟨δ, hδ, hg'⟩
    obtain ⟨δ0, hδ0, k0, hk0, rfl⟩ := hlast g g' (key _ hg)
    refine ⟨?_, ?_⟩
    · rw [hφ.lev k0 hk0, one_mul, hφ.aut.left _ hδ0]
    · rw [hmul, hmul, hrat _ hδ0, hG.muK _ hk0, one_mul, mul_one]
  have hweight : ∀ x ∈ (X (dict h).1).dom, ∀ b ∈ Bor (X (dict h).1).Ψ V.rank,
      Q (T (rmul x b)) = bchar (la (dict h).1) b * Q (T x) ∧ rmul x b ∈ (X (dict h).1).dom := by
    intro x hx b hb
    have hb' : ∀ ρ, UpT (Matrix.of (T b ρ)) := fun ρ => hb (ε ρ)
    refine ⟨?_, ReciprocityTheory.ChartRestriction.G.FD.OrthogonalFrameDomain.rmul_mem_dom _ hx hb⟩
    have h1 := hQ.2 (T x) ((hT x).1 hx) _ hb'
    refine h1.trans ?_
    congr 1
    unfold bchar
    refine Fintype.prod_equiv ε _ _ fun ρ => Finset.prod_congr rfl fun a _ => ?_
    beta_reduce
    rw [hwe _ ρ (ε ρ) (hε ρ) a, add_sub_cancel_right]
    rfl
  have hinv : ∀ δ ∈ (X (dict h).1).Γ, ∀ x ∈ (X (dict h).1).dom,
      Q (T (lact δ x)) = Q (T x) ∧ lact δ x ∈ (X (dict h).1).dom := by
    intro δ hδ x hx
    have hx' := (hT x).1 hx
    constructor
    · obtain ⟨u, hu, b, hb, hxb⟩ := exists_decomp _ _ _ h₀ A hA (T x) hx'
      let y : Frame (X (dict h).1).Ψ V.rank := fun τ => (A (ε.symm τ) * u (ε.symm τ) * x0Mat M (ε.symm τ) : Mt V.rank)
      have hy : T y = fun ρ => (A ρ * u ρ * x0Mat M ρ : Mt V.rank) := by
        funext ρ
        show (A (ε.symm (ε ρ)) * u (ε.symm (ε ρ)) * x0Mat M (ε.symm (ε ρ)) : Mt V.rank) = _
        rw [Equiv.symm_apply_apply]
      let d : D.what₂.Tau → Mt V.rank := fun ρ => (δ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D ρ)
      let u' : D.what₂.Tau → Mt V.rank := fun ρ => (A ρ)⁻¹ * (d ρ * (A ρ * u ρ))
      have hu' : u' ∈ UG (gramAt D V) := fun ρ =>
        uh_mul (uh_inv (hH ρ) (hA ρ)) (uh_mul (hΓ δ hδ ρ) (uh_mul (hA ρ) (hu ρ)))
      have hy' : T (lact δ y) = fun ρ => (A ρ * u' ρ * x0Mat M ρ : Mt V.rank) := by
        funext ρ
        rw [hTl, hy]
        show d ρ * (A ρ * u ρ * x0Mat M ρ) = A ρ * ((A ρ)⁻¹ * (d ρ * (A ρ * u ρ))) * x0Mat M ρ
        rw [mul_nonsing_inv_cancel_left _ _ (hAd ρ).isUnit]
        simp only [Matrix.mul_assoc]
      obtain ⟨⟨γ₁, hγ₁, e₁⟩, f₁⟩ := hunit u hu y hy
      obtain ⟨⟨γ₂, hγ₂, e₂⟩, f₂⟩ := hunit u' hu' _ hy'
      have e₃ : lact γ₂ (lact δ y) = lact (γ₂ * δ * γ₁⁻¹) (lact γ₁ y) := by
        rw [← lact_mul, ← lact_mul, inv_mul_cancel_right]
      rw [e₃] at e₂
      obtain ⟨g₁, g₂⟩ := hsame _ _ _ _ (mul_mem (mul_mem hγ₂ hδ) (inv_mem hγ₁)) e₁ e₂
      have hQy : Q (T (lact δ y)) = Q (T y) := by
        apply mul_left_cancel₀ (hmu0 (h * L u))
        rw [f₁, ← g₂, f₂, g₁]
      have hmem : ∀ v ∈ UG (gramAt D V), (fun ρ => (A ρ * v ρ * x0Mat M ρ : Mt V.rank)) ∈
          frDoms (gramAt D V) (fun ρ => nNeg (M.ε ρ)) := by
        intro v hv
        have := hst (fun ρ => A ρ * v ρ) (fun ρ => uh_mul (hA ρ) (hv ρ)) (fun _ => 1) (fun _ => upT_one) _ hx0d
        simp only [Matrix.mul_one] at this
        exact this
      have k₁ := hQ.2 (T y) (hy ▸ hmem u hu) b hb
      have k₂ := hQ.2 (T (lact δ y)) (hy' ▸ hmem u' hu') b hb
      have t₁ : T x = fun ρ => (Matrix.of (T y ρ) * b ρ : Mt V.rank) := by
        funext ρ
        rw [hy]
        exact hxb ρ
      have t₂ : T (lact δ x) = fun ρ => (Matrix.of (T (lact δ y) ρ) * b ρ : Mt V.rank) := by
        funext ρ
        rw [hTl, hTl, t₁]
        exact (Matrix.mul_assoc (d ρ) (Matrix.of (T y ρ)) (b ρ)).symm
      rw [t₂, k₂, hQy, ← k₁, ← t₁]
    · rw [hT]
      have := hst _ (hΓ δ hδ) (fun _ => 1) (fun _ => upT_one) _ hx'
      simp only [Matrix.mul_one] at this
      rw [show T (lact δ x) = _ from funext (hTl δ x)]
      exact this
  refine ⟨fun x => if x ∈ (X (dict h).1).dom then (c (dict h).1 * mu h)⁻¹ * Q (T x) else 0,
    fun x hx => if_neg hx, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hd : Differentiable ℂ T := by
      simp only [T]
      fun_prop
    refine ((hQ.1.comp hd.differentiableOn fun x hx => (hT x).1 hx).const_mul (c (dict h).1 * mu h)⁻¹).congr ?_
    intro x hx
    exact if_pos hx
  · intro x hx b hb
    obtain ⟨h1, h2⟩ := hweight x hx b hb
    simp only [if_pos hx, if_pos h2, h1]
    ring
  · intro δ hδ x hx
    obtain ⟨h1, h2⟩ := hinv δ hδ x hx
    simp only [if_pos hx, if_pos h2, h1, hG.chi _ δ hδ, one_mul]
  · intro g x hg
    obtain ⟨γg, -, hfr, -⟩ := hG.base.2.2 g
    have key : ∀ p : Σ k, Frame (X k).Ψ V.rank, p = ⟨(dict h).1, x⟩ → p.2 ∈ (X p.1).dom →
        (∀ ρ (τ : (X p.1).Ψ), τ.1 = tauE D ρ → mat p.2 τ =
          reindex (finCongr rfl) (finCongr rfl) (archM V (θ ρ) (γg * g) * x0Mat M ρ)) →
        x ∈ (X (dict h).1).dom ∧ ∀ ρ, Matrix.of (T x ρ) = archM V (θ ρ) (γg * g) * x0Mat M ρ := by
      rintro p rfl h1 h2
      exact ⟨h1, fun ρ => h2 ρ (ε ρ) (hε ρ)⟩
    obtain ⟨hx, hxa⟩ := key _ hg (hdom g) hfr
    let u : D.what₂.Tau → Mt V.rank := fun ρ => (A ρ)⁻¹ * archM V (θ ρ) (γg * g)
    have hu : u ∈ UG (gramAt D V) := fun ρ => uh_mul (uh_inv (hH ρ) (hA ρ)) (hUG _ ρ)
    have hxu : T x = fun ρ => (A ρ * u ρ * x0Mat M ρ : Mt V.rank) := by
      funext ρ
      show _ = A ρ * ((A ρ)⁻¹ * archM V (θ ρ) (γg * g)) * x0Mat M ρ
      rw [mul_nonsing_inv_cancel_left _ _ (hAd ρ).isUnit]
      exact hxa ρ
    obtain ⟨⟨γ₁, hγ₁, e₁⟩, f₁⟩ := hunit u hu x hxu
    obtain ⟨g₁, g₂⟩ := hsame _ _ _ _ hγ₁ hg e₁
    rw [g₁, g₂] at f₁
    simp only [if_pos hx]
    have := hmu0 h
    have := hG.cNe (dict h).1
    field_simp
    rw [f₁]
end GlobalTheory.HolDict.IntoSec
