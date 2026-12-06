-- Prove2me | solution 1 for GlobalTheory.T.thetaStepDistribution_equivariant_rational
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:25:19.772284+00:00
-- url     : https://prove2.me/submissions/9224eec1-eed4-471a-8796-9ea75f82b73e

import Mathlib
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_ff.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRationalStatement
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_5c.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_La_index_ne_zero
import Theorems.hex_2d.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_semiChar_of_HfInt
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_self_dual_lattice
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_Host_HChar_resFin_apply
import Theorems.hex_db.hex_b5.Thm_Formalism_L2_Host_HChar_resFin_mul
import Theorems.hex_be.hex_a4.Thm_Formalism_L2_Host_HChar_resInf_mul
import Theorems.hex_69.hex_32.Thm_Formalism_L2_Ker_divLat_gmap_iff
import Theorems.hex_aa.hex_71.Thm_Formalism_L2_Ker_homAt_gmap_iff
import Theorems.hex_09.hex_78.Thm_Formalism_L2_Ker_indSmooth_of
import Theorems.hex_4e.hex_3a.Thm_Formalism_L2_Ker_jetOp_coe
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_Ker_modulus_pos
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_34.hex_44.Thm_GlobalTheory_GO_ChSrc_jetInVV_trueWt
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_GO_ChSrc_nuEnd_eq
import Theorems.hex_34.hex_29.Thm_GlobalTheory_GO_ChSrc_trueWt_eq
import Theorems.hex_a1.hex_71.Thm_GlobalTheory_HeckeProduct_localIdele_snd_ne
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_HeckeProduct_localIdele_snd_self
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_HeckeProduct_productRule
import Theorems.hex_57.hex_58.Thm_GlobalTheory_JetDeg_VV_hom
import Theorems.hex_f1.hex_4a.Thm_GlobalTheory_JetIdentity_map_desc
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_07.hex_80.Thm_GlobalTheory_KerT_RatLaw_coe_rho
import Theorems.hex_10.hex_a3.Thm_GlobalTheory_KerT_RatLaw_det_matAt
import Theorems.hex_d4.hex_98.Thm_GlobalTheory_KerT_RatLaw_even_rank
import Theorems.hex_b5.hex_c3.Thm_GlobalTheory_KerT_RatLaw_inf_eq
import Theorems.hex_6b.hex_2c.Thm_GlobalTheory_KerT_RatLaw_jetMap_congr
import Theorems.hex_c9.hex_aa.Thm_GlobalTheory_KerT_RatLaw_jetMap_subst
import Theorems.hex_52.hex_38.Thm_GlobalTheory_KerT_RatLaw_locK_eq_zpow
import Theorems.hex_2e.hex_e8.Thm_GlobalTheory_KerT_RatLaw_map_blockAct
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_KerT_RatLaw_map_jetMap
import Theorems.hex_74.hex_a6.Thm_GlobalTheory_KerT_RatLaw_ordDet_gmap
import Theorems.hex_51.hex_89.Thm_GlobalTheory_KerT_RatLaw_scal_pull
import Theorems.hex_1b.hex_24.Thm_GlobalTheory_KerT_RatLaw_weights
import Theorems.hex_d6.hex_5f.Thm_GlobalTheory_KerT_RatLaw_xi_tame
import Theorems.hex_49.hex_28.Thm_GlobalTheory_KerT_RatLaw_xi_unr
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_Mem_Col2_ChiFacLaw_chiLaw_ambOf
import Theorems.hex_80.hex_76.Thm_GlobalTheory_Mem_Col2_ChiFacLaw_star_det_mul
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_Mem_Col2_IndEq_Wx_pull
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_Mem_Col2_IndEq_apply_mem_gmap
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_Mem_Col2_IndEq_conjH_apply
import Theorems.hex_f7.hex_6f.Thm_GlobalTheory_Mem_Col2_IndEq_gmap_toAddSubgroup
import Theorems.hex_da.hex_96.Thm_GlobalTheory_Mem_Col2_IndEq_index_per_ne_zero
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_Mem_Col2_IndEq_perO_gmap
import Theorems.hex_f6.hex_31.Thm_GlobalTheory_Mem_Col2_IndEq_twO_gmap
import Theorems.hex_c2.hex_bb.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_int_iff
import Theorems.hex_a7.hex_14.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_matOf_unitary
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_mem_lat
import Theorems.hex_6b.hex_e8.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_smulLat_matOf
import Theorems.hex_03.hex_45.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_stdH_vec
import Theorems.hex_cc.hex_04.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_symm_single
import Theorems.hex_6a.hex_b9.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_span
import Theorems.hex_79.hex_bc.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_spanE
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_surj
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_7b.hex_ae.Thm_GlobalTheory_Mem_ReadEx_le_exp_neg_one
import Theorems.hex_d7.hex_8e.Thm_GlobalTheory_Mem_ReadEx_map_toIdl_eq_one
import Theorems.hex_25.hex_4a.Thm_GlobalTheory_Mem_ReadEx_toIdl_snd
import Theorems.hex_21.hex_26.Thm_GlobalTheory_Mem_ReadTwist_finAf_mem_intU_iff
import Theorems.hex_fa.hex_03.Thm_GlobalTheory_Mem_ReadTwist_local_mem_suppAt
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_Mem_ReadTwist_local_mem_unitIdl
import Theorems.hex_c8.hex_a8.Thm_GlobalTheory_Mem_ReadTwist_mem_above
import Theorems.hex_94.hex_21.Thm_GlobalTheory_Mem_ReadTwist_trivOn
import Theorems.hex_13.hex_da.Thm_GlobalTheory_MomT_CocInt_coc_add_left
import Theorems.hex_6d.hex_09.Thm_GlobalTheory_MomT_CocInt_coc_int
import Theorems.hex_bd.hex_dc.Thm_GlobalTheory_MomT_CocInt_coc_zero_left
import Theorems.hex_01.hex_51.Thm_GlobalTheory_MomT_CocInt_hv_smul
import Theorems.hex_02.hex_0b.Thm_GlobalTheory_MomT_CocInt_mem_per_iff
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_MomT_ThShape_Wx_mul
import Theorems.hex_54.hex_83.Thm_GlobalTheory_MomT_ThShape_Wx_sum
import Theorems.hex_20.hex_ca.Thm_GlobalTheory_MomT_ThShape_coc_neg_sub
import Theorems.hex_6b.hex_e1.Thm_GlobalTheory_MomT_ThShape_embH_injective
import Theorems.hex_92.hex_b7.Thm_GlobalTheory_MomT_ThShape_hatS_ind
import Theorems.hex_20.hex_e6.Thm_GlobalTheory_MomT_ThShape_loc_index_ne_zero
import Theorems.hex_d8.hex_e8.Thm_GlobalTheory_MomT_ThShape_mem_loc_self
import Theorems.hex_4d.hex_b0.Thm_GlobalTheory_MomT_ThShape_mem_of_inv_smul
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_MomT_ThShape_relIndex_dvd_of_le
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_MomT_ThShape_repsOf_spec
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_MomT_ThShape_reps_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_MomT_ThShape_reps_shift
import Theorems.hex_7a.hex_1c.Thm_GlobalTheory_MomT_ThShape_sum_reps_eq
import Theorems.hex_f6.hex_bc.Thm_GlobalTheory_MomT_exists_lift_halfAO
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_MuConj_mem_divs_of_mem
import Theorems.hex_9c.hex_b7.Thm_GlobalTheory_NormOneProd_exists_val_eq
import Theorems.hex_53.hex_71.Thm_GlobalTheory_NormOneProd_split_unit
import Theorems.hex_84.hex_47.Thm_GlobalTheory_NormOneUnit_disjoint_vGs_QE
import Theorems.hex_08.hex_56.Thm_GlobalTheory_NormOneUnit_evP_toRInt
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_NormOneUnit_exists_quot
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_NormOneUnit_inf_eq_one
import Theorems.hex_a9.hex_cf.Thm_GlobalTheory_NormOneUnit_locK_tame
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_87.hex_ef.Thm_GlobalTheory_NormOneUnit_valued_lt_of_mem
import Theorems.hex_a2.hex_fc.Thm_GlobalTheory_OrdDetConj_ordDet_conj_finite
import Theorems.hex_0a.hex_8f.Thm_GlobalTheory_PeriodIdealUnit_locP_AA_eq_one
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PeriodTransport_seam_lattices
import Theorems.hex_e3.hex_65.Thm_GlobalTheory_Proof_NarrowJetMoments_conjP_notMem_rowSG
import Theorems.hex_a4.hex_b4.Thm_GlobalTheory_Proof_NarrowJetMoments_good_of_mem_QE
import Theorems.hex_8c.hex_c4.Thm_GlobalTheory_Proof_NarrowJetMoments_mem_vGs_iff
import Theorems.hex_6d.hex_3d.Thm_GlobalTheory_Proof_NarrowJetMoments_natCast_mem_conjP
import Theorems.hex_d4.hex_29.Thm_GlobalTheory_Proof_NarrowJetMoments_notMem_rowSG
import Theorems.hex_54.hex_8c.Thm_GlobalTheory_RepsMod_exists_reps
import Theorems.hex_1c.hex_f4.Thm_GlobalTheory_RepsMod_reps_facts
import Theorems.hex_0d.hex_bf.Thm_GlobalTheory_SCV_contDiff_of_differentiable
import Theorems.hex_5f.hex_a1.Thm_GlobalTheory_SplitUnram_natCast_notMem_sq
import Theorems.hex_a0.hex_de.Thm_GlobalTheory_T_jetC_constr_aeval_monomial
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_T_localChar_eq_heckeChar_localComponent_of_values
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_T_tame_character_values_eq_heckeChar_local_values
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_ThetaMove_BadPrimes_absNorm_eq_of_split
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_ThetaMove_BadPrimes_notMem_sq_of_split
import Theorems.hex_0f.hex_30.Thm_GlobalTheory_ThetaMove_LatticeFacts_al_sign
import Theorems.hex_3e.hex_29.Thm_GlobalTheory_ThetaMove_LatticeFacts_exp_pi_int
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_ThetaMove_SeamMoves_aa_fg
import Theorems.hex_f6.hex_4f.Thm_GlobalTheory_ThetaMove_SeamMoves_aa_ne_bot
import Theorems.hex_ac.hex_24.Thm_GlobalTheory_ThetaMove_SeamMoves_alV_eq
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_ThetaMove_SeamMoves_delta_ne_zero
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_ThetaMove_SeamMoves_form_reidx
import Theorems.hex_c4.hex_2b.Thm_GlobalTheory_ThetaMove_SeamMoves_isHerm_formV
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_ThetaMove_Transport_inter_transport
import Theorems.hex_74.hex_85.Thm_GlobalTheory_ThetaMove_qIntAll_of_latAll
import Theorems.hex_24.hex_b4.Thm_P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
namespace GlobalTheory.JetIdentity
open MvPolynomial
section Lin
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
omit [Fintype ι]
end Lin
end GlobalTheory.JetIdentity
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Jet
open MvPolynomial
variable {X : Fields} {a b : ℕ}
theorem jetMap_pull (A : Amb X) (n : X.Tau → ℕ) (f : Sp X.E a ≃ₗ[X.E] Sp X.E a) (f' : Sp X.E b ≃ₗ[X.E] Sp X.E b)
    (G : VCx X.Tau a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) (Q : Pol X.K X.Tau a) :
    jetMap (jetC A.cD fun z => G (A.pullV a b f f' z)) n (map A.σ₀ Q) =
      A.σ₀ (∏ τ, X.emb τ ((LinearEquiv.det f : X.Eˣ) : X.E) ^ n τ) •
        Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (matAt f'.symm τ).map A.σ₀)
          (jetMap (jetC A.cD G) n (map A.σ₀ (Formalism.GradedWeylDivisibility.blockAct X.K (matAt f) Q))) := by
  have ch := GlobalTheory.T.jetC_constr_aeval_monomial X.Tau a b A.cD G (fun τ => (matAt f τ).map A.σ₀) (fun τ => (matAt f'.symm τ).map A.σ₀) hG
  have e0 : (fun z => G (A.pullV a b f f' z)) = fun z : VCx X.Tau a b => G fun τ i j => ∑ k : Fin b, ∑ l : Fin a,
      (matAt f'.symm τ).map A.σ₀ i k * z τ k l * (matAt f τ).map A.σ₀ l j := by
    funext z
    refine congrArg G (funext fun τ => funext fun i => funext fun j => ?_)
    simp only [Amb.pullV, matAt, Matrix.map_apply, LinearMap.toMatrix'_apply, Fields.embC, RingHom.comp_apply, LinearEquiv.coe_coe]
  have e1 := jetMap_subst (J := jetC A.cD G) (fun τ => (matAt f τ).map A.σ₀) (fun τ => (matAt f'.symm τ).map A.σ₀) ch n
    (map A.σ₀ Q)
  rw [e0, e1, map_blockAct, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← det_matAt, map_pow, RingHom.map_det]
  rfl
end Jet
end GlobalTheory.KerT.RatLaw
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Jet
open MvPolynomial
variable {X : Fields} {a b : ℕ}
theorem jetOp_pull (A : Amb X) (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
    (hV : JetInVV X.K lam lam' n) (γ : UF X.E a) (γ' : UF X.E b) (G : VCx X.Tau a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G)
    (u₁ u₂ : ℂ) (r : X.K) (hu : u₁ = A.σ₀ r * u₂)
    (h₁ : ∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
      ∃ k : X.K, A.σ₀ k = u₁ * jetC A.cD (fun z => G (A.pullV a b γ.1 γ'.1 z)) m)
    (h₂ : ∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
      ∃ k : X.K, A.σ₀ k = u₂ * jetC A.cD G m) :
    jetOp lam lam' (fun m => desc A.σ₀ (u₁ * jetC A.cD (fun z => G (A.pullV a b γ.1 γ'.1 z)) m)) n =
      (r * (∏ τ, X.emb τ ((LinearEquiv.det γ.1 : X.Eˣ) : X.E) ^ ((n τ : ℤ) - (lam τ).detShift)) *
          ∏ τ, X.emb τ ((LinearEquiv.det γ'.1 : X.Eˣ) : X.E) ^ (lam' τ).detShift) •
        (rhoVr X.emb lam' (ufGL X.E b γ') ∘ₗ jetOp lam lam' (fun m => desc A.σ₀ (u₂ * jetC A.cD G m)) n ∘ₗ
          rhoVr X.emb lam (ufGL X.E a γ⁻¹)) := by
  refine LinearMap.ext fun P => Subtype.ext (map_injective A.σ₀ A.σ₀.injective ?_)
  have hom : ∀ (Q : VV X.K lam) τ, IsWeightedHomogeneous (GlobalTheory.JetDeg.posW a τ) (map A.σ₀ (Q : Pol X.K X.Tau a))
      (∑ i, (lam τ).natW i) := fun Q τ d hd => GlobalTheory.JetDeg.VV_hom lam τ Q.2 fun h0 => hd (by rw [coeff_map, h0, map_zero])
  have sm : ∀ {c : ℕ} (k : X.K) (Q : Pol X.K X.Tau c), map A.σ₀ (k • Q) = A.σ₀ k • map A.σ₀ Q := fun k Q => by
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  have js : ∀ (u : ℂ) (J : (DVar X.Tau a b →₀ ℕ) → ℂ),
      (∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
        ∃ k : X.K, A.σ₀ k = u * J m) → ∀ Q : VV X.K lam,
      map A.σ₀ (jetOp lam lam' (fun m => desc A.σ₀ (u * J m)) n Q : Pol X.K X.Tau b) =
        u • jetMap J n (map A.σ₀ (Q : Pol X.K X.Tau a)) := fun u J h Q => by
    rw [jetOp_coe _ _ _ hV, map_jetMap, jetMap_congr lam n _ (fun m => u * J m) (fun m hm => GlobalTheory.JetIdentity.map_desc _ (h m hm)) (hom Q)]
    exact LinearMap.congr_fun (GlobalTheory.JetIdentity.jetLin_smul u J) _
  have e2 : LinearEquiv.det (γ⁻¹).1 = (LinearEquiv.det γ.1)⁻¹ := by rw [Subgroup.coe_inv, map_inv]
  have e3 : (γ⁻¹).1.symm = γ.1 := rfl
  rw [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.comp_apply, LinearMap.comp_apply, coe_rho, smul_smul, sm, map_blockAct,
    js _ _ h₁, js _ _ h₂, jetMap_pull A n _ _ G hG, coe_rho, sm, e2, e3, LinearMap.map_smul, map_smul, map_smul, smul_smul,
    smul_smul, smul_smul, hu, mul_right_comm, ← map_mul, mul_right_comm (A.σ₀ _), ← map_mul, scal_pull]
end Jet
end GlobalTheory.KerT.RatLaw
end
end
section
open NumberField IsDedekindDomain WithZero
noncomputable section
namespace GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
section Val
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
end Val
end GlobalTheory.CharVal
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Host
namespace GlobalTheory.MuConj
theorem g_notMem {X : Fields} {Pr : Primes X} (h : Pr.Ok) (P : HeightOneSpectrum (𝓞 X.E)) (h1 : P ∉ Pr.vGs)
    (h2 : conjPrime₂ P ∉ Pr.vGs) (i : Fin 2) : ((Pr.g i : ℕ) : 𝓞 X.E) ∉ P.asIdeal := by
  classical
  intro hm
  have hg : ((Pr.g i : ℕ) : 𝓞 X.E) ≠ 0 := Nat.cast_ne_zero.2 (h.g_prime i).ne_zero
  rw [← h.piG_norm i] at hm hg
  have hsub : ∀ Q, Q ∈ Pr.vG i → Q ∈ Pr.vGs := by
    intro Q hQ
    unfold Primes.vGs
    rw [Finset.mem_union]
    fin_cases i
    · exact Or.inl hQ
    · exact Or.inr hQ
  have hne : X.conjO (Pr.piG i) ≠ 0 := right_ne_zero_of_mul hg
  rcases P.isPrime.mem_or_mem hm with h3 | h3
  · refine h2 (hsub _ (mem_divs_of_mem hne ?_))
    show cO X.E (cO X.E (Pr.piG i)) ∈ P.asIdeal
    rw [cO_cO]
    exact h3
  · exact h1 (hsub _ (mem_divs_of_mem hne h3))
end GlobalTheory.MuConj
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem afIso_units_inv_mul_self_eq_one (z : (AfE F E)ˣ) (Q : HeightOneSpectrum (𝓞 E)) :
    afIso F E ((z⁻¹ : (AfE F E)ˣ) : AfE F E) Q * afIso F E (z : AfE F E) Q = 1 := by
  have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (Units.inv_mul z))
  simp only [map_mul, map_one] at e
  exact e
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem mem_intU_of_forall_valued_afIso_eq_one {z : (AfE F E)ˣ}
    (hz : ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v (afIso F E (z : AfE F E) Q) = 1) : z ∈ intU F E := by
  rw [intU, Submonoid.mem_units_iff]
  refine ⟨(mem_rInt_iff F E _).mpr fun Q => (hz Q).le, (mem_rInt_iff F E _).mpr fun Q => ?_⟩
  have e := congrArg Valued.v (afIso_units_inv_mul_self_eq_one z Q)
  rw [map_mul, hz Q, mul_one, map_one] at e
  exact e.le
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem valued_eq_one_of_valued_sub_lt_one_of_eq_one {Q : HeightOneSpectrum (𝓞 E)} {a c : Q.adicCompletion E}
    (hc : Valued.v c = 1) (h : Valued.v (a - c) < 1) : Valued.v a = 1 := by
  have e : a = (a - c) + c := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact h), hc]
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem value_of_congr (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) {P : HeightOneSpectrum (𝓞 E)} {u : (AfE F E)ˣ} {y : RInt F E}
    (hy : (y : AfE F E) = u) {b : 𝓞 E} (hb : b ∉ P.asIdeal) {x : Eˣ} (hx : (x : E) = b)
    (h1 : y - toRInt F E b ∈ P.asIdeal.map (toRInt F E))
    (h2 : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → y - 1 ∈ Q.asIdeal.map (toRInt F E)) :
    u ∈ intU F E ∧ σ ((μ u : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by

  have hb1 : Valued.v (algebraMap E (P.adicCompletion E) (b : E)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact val_eq_one hb
  have hP : Valued.v (evP F P (u : AfE F E) - algebraMap E (P.adicCompletion E) (b : E)) < 1 := by
    have := valued_lt_of_mem h1
    rwa [AddSubgroupClass.coe_sub, map_sub, evP_toRInt, hy] at this
  have hQ : ∀ Q, Q ≠ P → Valued.v (evP F Q (u : AfE F E) - 1) < 1 := by
    intro Q hQ
    have := valued_lt_of_mem (h2 Q hQ)
    rwa [AddSubgroupClass.coe_sub, OneMemClass.coe_one, map_sub, map_one, hy] at this
  have hu : ∀ Q, Valued.v (afIso F E (u : AfE F E) Q) = 1 := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      exact valued_eq_one_of_valued_sub_lt_one_of_eq_one hb1 hP
    · exact valued_eq_one_of_valued_sub_lt_one_of_eq_one (map_one _) (hQ Q hQP)
  have huI : u ∈ intU F E := mem_intU_of_forall_valued_afIso_eq_one hu
  refine ⟨huI, ?_⟩

  set a := Neutral.B1.localIdele E P (atFin P x) with ha
  set w : (AfE F E)ˣ := finAf F E a with hw
  have hwP : afIso F E (w : AfE F E) P = algebraMap E (P.adicCompletion E) (b : E) := by
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_self, ← hx]
    rfl
  have hwQ : ∀ Q, Q ≠ P → afIso F E (w : AfE F E) Q = 1 := by
    intro Q hQ
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_ne E P Q hQ]
  have hwI : w ∈ intU F E := by
    refine mem_intU_of_forall_valued_afIso_eq_one fun Q => ?_
    by_cases hQP : Q = P
    · subst hQP
      rw [hwP]
      exact hb1
    · rw [hwQ Q hQP]
      exact map_one _

  set t : (AfE F E)ˣ := u * w⁻¹ with ht_def
  have hut : u = t * w := by rw [ht_def, inv_mul_cancel_right]
  have htI : t ∈ intU F E := Subgroup.mul_mem _ huI (Subgroup.inv_mem _ hwI)
  have hcomp : ∀ Q, afIso F E (t : AfE F E) Q * afIso F E (w : AfE F E) Q = afIso F E (u : AfE F E) Q := by
    intro Q
    have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (congrArg Units.val hut))
    simp only [Units.val_mul, map_mul] at e
    exact e.symm
  have hlt : ∀ Q, Valued.v (evP F Q ((t : AfE F E) - 1)) < 1 := by
    intro Q
    rw [map_sub, map_one]
    by_cases hQP : Q = P
    · subst hQP
      have e : (evP F Q (t : AfE F E) - 1) * algebraMap E (Q.adicCompletion E) (b : E) =
          evP F Q (u : AfE F E) - algebraMap E (Q.adicCompletion E) (b : E) := by
        rw [_root_.sub_mul, one_mul]
        show afIso F E (t : AfE F E) Q * algebraMap E (Q.adicCompletion E) (b : E) - _ = afIso F E (u : AfE F E) Q - _
        rw [← hwP, hcomp]
      have e2 := congrArg Valued.v e
      rw [map_mul, hb1, mul_one] at e2
      rw [e2]
      exact hP
    · have e : evP F Q (t : AfE F E) = evP F Q (u : AfE F E) := by
        show afIso F E (t : AfE F E) Q = afIso F E (u : AfE F E) Q
        rw [← hcomp, hwQ Q hQP, mul_one]
      rw [e]
      exact hQ Q hQP
  have ht1 : ξ.1 (toIdl F E t) = 1 := map_toIdl_eq_one ht htI fun Q _ => le_exp_neg_one (hlt Q)
  have hσt : σ ((μ t : Kˣ) : K) = 1 := by
    rw [← h.apply (toIdl F E t) t (toIdl_snd t).symm, ht1]
    rfl
  have hσw : σ ((μ w : Kˣ) : K) = ((ξ.1 a : ℂˣ) : ℂ) := (h.apply a w (afIso_finAf F E a)).symm
  rw [hut, map_mul, Units.val_mul, map_mul, hσt, one_mul, hσw]
  rfl
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem exists_isResChar (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ χ, IsResChar μ P χ := by
  classical
  have hne : ∀ b : 𝓞 E, b ∉ P.asIdeal → ((b : 𝓞 E) : E) ≠ 0 := by
    intro b hb h0
    apply hb
    have hb0 : b = 0 := by exact_mod_cast h0
    rw [hb0]
    exact P.asIdeal.zero_mem
  have hnm : ∀ (a : (𝓞 E ⧸ P.asIdeal)ˣ) (b : 𝓞 E), Ideal.Quotient.mk P.asIdeal b = a → b ∉ P.asIdeal := by
    intro a b hb hmem
    have h0 : Ideal.Quotient.mk P.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact a.ne_zero (hb ▸ h0)
  choose lift hlift using fun a : (𝓞 E ⧸ P.asIdeal)ˣ => Ideal.Quotient.mk_surjective (a : 𝓞 E ⧸ P.asIdeal)
  let xl : (𝓞 E ⧸ P.asIdeal)ˣ → Eˣ := fun a => Units.mk0 _ (hne (lift a) (hnm a _ (hlift a)))
  let f : (𝓞 E ⧸ P.asIdeal)ˣ → Kˣ := fun a => μ (finAf F E (Neutral.B1.localIdele E P (atFin P (xl a))))
  have hf : ∀ a, σ ((f a : Kˣ) : K) = ((ξ.locK P (xl a) : ℂˣ) : ℂ) := fun a => (h (Neutral.B1.localIdele E P (atFin P (xl a)))).symm
  have hwd : ∀ (x y : Eˣ) (b c : 𝓞 E), (x : E) = b → (y : E) = c → c ∉ P.asIdeal → b - c ∈ P.asIdeal →
      ξ.locK P x = ξ.locK P y := by
    intro x y b c hx hy hc hbc
    apply locK_tame (ht P)
    · rw [hy]
      exact val_eq_one hc
    · rw [hx, hy]
      have hsub : ((b : E) - (c : E)) = ((b - c : 𝓞 E) : E) := by push_cast; ring
      rw [hsub]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem P (b - c)).mpr hbc
  have key : ∀ (a : (𝓞 E ⧸ P.asIdeal)ˣ) (b : 𝓞 E) (x : Eˣ), Ideal.Quotient.mk P.asIdeal b = a → (x : E) = b →
      σ ((f a : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by
    intro a b x hb hx
    rw [hf a, hwd x (xl a) b (lift a) hx rfl (hnm a _ (hlift a)) (Ideal.Quotient.eq.mp (hb.trans (hlift a).symm))]
  let χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ :=
    { toFun := f
      map_one' := by
        apply Units.ext
        apply σ.injective
        have h1 := key 1 1 1 (by simp) (by simp)
        rw [map_one, Units.val_one] at h1
        rw [h1, Units.val_one, map_one]
      map_mul' := by
        intro a c
        apply Units.ext
        apply σ.injective
        have h1 := key (a * c) (lift a * lift c) (xl a * xl c) (by rw [map_mul, hlift a, hlift c]; rfl) (by simp [xl])
        rw [map_mul, Units.val_mul] at h1
        rw [Units.val_mul, map_mul, h1, hf, hf] }
  refine ⟨χ, ?_⟩
  intro v hv u a b hb hs h1 h2
  have hbP := hnm a b hb
  have hv2 := (value_of_congr h ht (u := Units.map (RInt F E).subtype.toMonoidHom u) (y := (u : RInt F E)) rfl hbP
    (x := Units.mk0 _ (hne b hbP)) rfl h1 h2).2
  apply Units.ext
  apply σ.injective
  rw [hv2]
  exact (key a b _ hb rfl).symm
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem resChar_eq (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) (P : HeightOneSpectrum (𝓞 E)) (a : (𝓞 E ⧸ P.asIdeal)ˣ)
    (b : 𝓞 E) (x : Eˣ) (hx : (x : E) = b) (hb : Ideal.Quotient.mk P.asIdeal b = a) :
    σ ((resChar μ P a : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by
  classical
  have p1 : ∀ c : 𝓞 E, ((toRInt F E c : RInt F E) : AfE F E) = ((c : E) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) := by
    intro c
    rfl
  have p2 : ∀ (y : E) (Q : HeightOneSpectrum (𝓞 E)), afIso F E (y ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q = algebraMap E (Q.adicCompletion E) y := by
    intro y Q
    rw [afIso_tmul_one]
    rfl
  have p3 : ∀ (z : (P.adicCompletion E)ˣ), afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) P = z := by
    intro z
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_same (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) P (z : P.adicCompletion E)
  have p4 : ∀ (z : (P.adicCompletion E)ˣ) (Q : HeightOneSpectrum (𝓞 E)), Q ≠ P → afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) Q = 1 := by
    intro z Q hQ
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_of_ne (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) hQ (z : P.adicCompletion E)

  have hM : ∀ (Q : HeightOneSpectrum (𝓞 E)) (z : RInt F E), afIso F E (z : AfE F E) Q = 0 → z ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q z hz
    have hQ0 : (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact Q.ne_bot
    have hone : (1 : E) ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
      rw [FractionalIdeal.coe_ideal_mul_inv Q.asIdeal Q.ne_bot]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩

    have hval : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹, ∀ Q' : HeightOneSpectrum (𝓞 E), Q' ≠ Q →
        Q'.valuation E q ≤ 1 := by
      intro q hq Q' hQ'
      have hnle : ¬ Q.asIdeal ≤ Q'.asIdeal := by
        intro hle
        apply hQ'
        exact HeightOneSpectrum.ext ((Q.isMaximal.eq_of_le Q'.isPrime.ne_top hle).symm)
      obtain ⟨y, hyQ, hyQ'⟩ := Set.not_subset.mp hnle
      have hqy := (FractionalIdeal.mem_inv_iff hQ0).mp hq (algebraMap (𝓞 E) E y) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hyQ, rfl⟩)
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hqy
      have h1 : Q'.valuation E (q * algebraMap (𝓞 E) E y) ≤ 1 := by
        rw [← hr]
        exact HeightOneSpectrum.valuation_le_one Q' r
      have h2 : Q'.valuation E (algebraMap (𝓞 E) E y) = 1 := val_eq_one hyQ'
      rw [map_mul, h2, mul_one] at h1
      exact h1
    have hint : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) ∈ RInt F E := by
      intro q hq
      rw [mem_rInt_iff]
      intro Q'
      have hmul : afIso F E ((q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E)) Q' =
          afIso F E (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q' * afIso F E (z : AfE F E) Q' := by
        rw [map_mul]
        rfl
      rw [hmul, p2, map_mul]
      by_cases hQ' : Q' = Q
      · subst hQ'
        rw [hz, map_zero, mul_zero]
        exact zero_le
      · have hz1 := (mem_rInt_iff F E (z : AfE F E)).mp z.2 Q'
        have hc : Valued.v ((algebraMap E (Q'.adicCompletion E)) q) = Q'.valuation E q :=
          IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) Q' q
        rw [hc]
        exact mul_le_one' (hval q hq Q' hQ') hz1
    have key : ∀ t ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        ∃ w ∈ Q.asIdeal.map (toRInt F E), (w : AfE F E) = (t ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) := by
      intro t ht'
      refine FractionalIdeal.mul_induction_on ht' ?_ ?_
      · intro i hi j hj
        obtain ⟨i', hi', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
        refine ⟨toRInt F E i' * ⟨_, hint j hj⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi'), ?_⟩
        rw [Subring.coe_mul, p1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      · rintro x y ⟨w1, hw1, e1⟩ ⟨w2, hw2, e2⟩
        refine ⟨w1 + w2, Ideal.add_mem _ hw1 hw2, ?_⟩
        rw [Subring.coe_add, e1, e2, TensorProduct.add_tmul, add_mul]
    obtain ⟨w, hw, ew⟩ := key 1 hone
    have hwz : w = z := by
      apply Subtype.ext
      rw [ew, ← Algebra.TensorProduct.one_def, one_mul]
    exact hwz ▸ hw
  have hbP : b ∉ P.asIdeal := by
    intro hmem
    have h0 : Ideal.Quotient.mk P.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact a.ne_zero (hb ▸ h0)
  have hux : Formalism.L2.Host.IsUnitAt P (atFin P x) := by
    show Valued.v (algebraMap E (P.adicCompletion E) (x : E)) = 1
    have hc : Valued.v ((algebraMap E (P.adicCompletion E)) (x : E)) = P.valuation E (x : E) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) P (x : E)
    rw [hc, hx]
    exact val_eq_one hbP
  have hyU : finAf F E (Neutral.B1.localIdele E P (atFin P x)) ∈ intU F E :=
    (GlobalTheory.Mem.ReadTwist.finAf_mem_intU_iff _).mpr (GlobalTheory.Mem.ReadTwist.local_mem_unitIdl hux)
  let u : (RInt F E)ˣ := Submonoid.unitsEquivUnitsType _ ⟨_, hyU⟩
  have hu : ((u : RInt F E) : AfE F E) = (finAf F E (Neutral.B1.localIdele E P (atFin P x)) : AfE F E) := rfl
  have hs : Units.map (RInt F E).subtype.toMonoidHom u ∈ suppAt E (P.under (𝓞 F)) :=
    GlobalTheory.Mem.ReadTwist.local_mem_suppAt P _
  have hA : (u : RInt F E) - toRInt F E b ∈ P.asIdeal.map (toRInt F E) := by
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, p1]
    show afIso F E _ P - afIso F E _ P = 0
    rw [p3, p2]
    show algebraMap E (P.adicCompletion E) (x : E) - _ = 0
    rw [hx, sub_self]
  have hB : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → (u : RInt F E) - 1 ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q hQ
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, OneMemClass.coe_one, map_one]
    show afIso F E _ Q - 1 = 0
    rw [p4 _ Q hQ, sub_self]
  have hex := exists_isResChar h ht P
  have hIs := hex.choose_spec (P.under (𝓞 F)) rfl u a b hb hs hA hB
  have hv := (value_of_congr h ht (u := Units.map (RInt F E).subtype.toMonoidHom u) (y := (u : RInt F E)) rfl hbP hx hA hB).2
  rw [Formalism.L2.DIV.resChar, dif_pos hex, ← hIs]
  exact hv
end Res
end GlobalTheory.NormOneUnit
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
namespace GlobalTheory.ThetaMove.BadPrimes
open GlobalTheory.Proof.NarrowJetMoments
theorem bad_primes : ∀ (X : Fields) (Pr : Primes X) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S) (u : Pr.Word), X.Ok → Pr.Ok → IsSel X sel → Pr.T u ∈ S → (∀ k, Pr.g k ∈ S) → ∀ P ∈ Sall sel mu u, conjPrime₂ P ∉ Sall sel mu u ∧ (Ideal.absNorm P.asIdeal).Prime ∧ ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2 ∧ (((Pr.T u : ℕ) : 𝓞 X.E) ∈ P.asIdeal ↔ P ∈ Pr.vT u) := by
  classical
  intro X Pr sel S mu u hX hPr hsel hT hg P hP
  have hoff : ∀ Q ∈ rowSG Pr sel mu, ((Pr.T u : ℕ) : 𝓞 X.E) ∉ Q.asIdeal := fun Q hQ =>
    notMem_rowSG hPr hsel (hPr.T_prime u) hT (hPr.T_ne_g u) hQ
  have hmem : ∀ Q, Q ∈ Sall sel mu u ↔ Q ∈ Pr.vT u ∨ Q ∈ rowSG Pr sel mu := fun Q => by
    unfold Sall
    exact Finset.mem_union
  rcases (hmem P).1 hP with h | h
  · have hTP := T_mem hPr u ⟨P, h⟩
    refine ⟨fun hc => ?_, ?_, ?_, fun _ => h, fun _ => hTP⟩
    · rcases (hmem _).1 hc with h' | h'
      · apply conj_piT_notMem hPr u ⟨P, h⟩
        exact (mem_conjP P _).1 (decoFin_mem_of_mem_divs h')
      · exact hoff _ h' (natCast_mem_conjP.2 hTP)
    · rw [hPr.vT_norm u P h]
      exact hPr.T_prime u
    · rw [hPr.vT_norm u P h]
      exact (T_unif hX hPr u ⟨P, h⟩).2
  · have hn := hoff P h
    refine ⟨fun hc => ?_, ?_⟩
    · rcases (hmem _).1 hc with h' | h'
      · exact hn (natCast_mem_conjP.1 (T_mem hPr u ⟨_, h'⟩))
      · exact conjP_notMem_rowSG hX hPr hsel hg h h'
    have hlast : ((Pr.T u : ℕ) : 𝓞 X.E) ∈ P.asIdeal ↔ P ∈ Pr.vT u :=
      ⟨fun h' => absurd h' hn, fun h' => T_mem hPr u ⟨P, h'⟩⟩
    rcases Finset.mem_union.1 h with h1 | h1
    · obtain ⟨i, hi⟩ := mem_vGs_iff.1 h1
      rw [hPr.vG_norm i P hi]
      refine ⟨hPr.g_prime i, ?_, hlast⟩
      have hrk : 2 * X.f = Module.finrank ℚ X.E := by
        rw [← Module.finrank_mul_finrank ℚ X.F X.E, hX.rankE, ← hX.card_Tau, mul_comm]
        rfl
      have hcc : cO X.E (X.conjO (Pr.piG i)) = Pr.piG i := cO_cO _
      refine GlobalTheory.SplitUnram.natCast_notMem_sq X.E (cO X.E) (X.conjO (Pr.piG i)) (Pr.g i) cO_cO (hPr.g_prime i) ?_ ?_ ?_
        (hPr.vG_norm i) P hi
      · rw [hcc, mul_comm, hPr.piG_norm i]
      · rw [hcc]
        exact (hPr.piG_cop i).symm
      · rw [← hrk, ← hPr.vG_card i]
        rfl
    · obtain ⟨v, ⟨hs, ⟨hq, hq2⟩, -⟩, rfl⟩ := good_of_mem_QE h1
      rw [absNorm_eq_of_split hX.rankE hs hq (hsel v)]
      refine ⟨hq, ?_, hlast⟩
      have := notMem_sq_of_split hs hq2 (hsel v)
      rwa [map_natCast] at this
end GlobalTheory.ThetaMove.BadPrimes
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Mu
open Formalism.L2.Host (HChar ordF)
open GlobalTheory.CharVal (valuation_conjP)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ₀ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
theorem muAtT_eq (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (u : Pr.Word) (hT : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S)
    (ht : Ch.Tied σ₀ e m0 eta) (hc : MuqTieG (Pr := Pr) (R := R) sel mu cst σ₀ m0)
    (hξ : GlobalTheory.Mem.Col2.Reads σ₀ (mu : Chr X.F X.E X.K) ξ) (j : Fin R.m) (P : rowSG Pr sel mu) (a : X.Eˣ) :
    σ₀ (muAtT Ch sel mu cst j.1 P (a : X.E)) = ((((m0 j * ξ).locK P.1 a)⁻¹ : ℂˣ) : ℂ) := by
  classical
  have bad := GlobalTheory.ThetaMove.BadPrimes.bad_primes X Pr sel S mu u hX hPr hsel hT hg P.1 (Finset.mem_union_right _ P.2)
  have tw := (GlobalTheory.T.tame_character_values_eq_heckeChar_local_values X.F X.E X.K σ₀ _ ξ hξ (xi_tame hξ) P.1).2 bad.2.2.1
  have lk : ∀ y, ((((m0 j * ξ)⁻¹).locK P.1 y : ℂˣ) : ℂ) =
      (((m0 j).locK P.1 y : ℂˣ) : ℂ)⁻¹ * ((ξ.locK P.1 y : ℂˣ) : ℂ)⁻¹ := fun y => by
    rw [← mul_inv, ← Units.val_mul, ← Units.val_inv_eq_inv_val]
    rfl
  have un : ∀ (x : X.Eˣ) (y : 𝓞 X.E) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ), (x : X.E) = (y : X.E) →
      (c : 𝓞 X.E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal y → P.1.valuation X.E (x : X.E) = 1 := fun x y c h1 h2 => by
    rw [h1]
    exact GlobalTheory.NormOneUnit.val_eq_one fun hm => c.ne_zero (h2.trans (Ideal.Quotient.eq_zero_iff_mem.2 hm))
  refine GlobalTheory.T.localChar_eq_heckeChar_localComponent_of_values X.E X.K σ₀ P.1 (m0 j * ξ)⁻¹ _ _ bad.2.2.1 (fun q hq => ?_) (fun x y c h1 h2 => ?_) a
  · rw [lk]
    by_cases hP : P.1 ∈ Pr.vGs
    · rw [if_pos hP, hc j.1 j.2 P hP q hq, Units.val_inv_eq_inv_val, map_inv₀, tw q hq]
    · have hg' := GlobalTheory.MuConj.g_notMem hPr P.1 hP fun h => bad.1 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hv : ordE P.1 (q : X.E) = 1 := by
        rw [hq, ordE, GlobalTheory.CharVal.val_natCast_of_notMem_sq (Ideal.absNorm_mem _) bad.2.2.1, WithZero.log_exp, neg_neg]
      rw [if_neg hP, muqT, dif_pos j.2, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        map_inv₀, tw q hq, ht.muVal j P.1 hg', locK_eq_zpow ((ht.mu0 j).unr _ hg'), hv, zpow_one]
  · rw [lk]
    by_cases hP : P.1 ∈ Pr.vGs
    · have h3 : ξ.UnrAt P.1 := xi_unr (sel := sel) hξ fun h => by
        rcases (GlobalTheory.NormOneUnit.under_eq_iff hX.star_F hX.rankE (GlobalTheory.NormOneUnit.exists_star_ne hX) P.1 _).1
          (HeightOneSpectrum.ext (hsel (P.1.under (𝓞 X.F)))) with e | e
        · exact Finset.disjoint_left.1 (GlobalTheory.NormOneUnit.disjoint_vGs_QE mu hPr hsel hg) hP (e ▸ h)
        · exact bad.1 (Finset.mem_union_right _ (Finset.mem_union_right _ (e ▸ h)))
      rw [if_pos hP, GlobalTheory.NormOneUnit.locK_unr h3 (un x y c h1 h2), (ht.mu0 j).atg ⟨P.1, hP⟩ x y c h1 h2, chiP, dif_pos hP, chiAt,
        extChi, dif_pos j.2, Units.val_inv_eq_inv_val, map_inv₀, inv_inv, Units.val_one, inv_one, mul_one]
    · have hg' := GlobalTheory.MuConj.g_notMem hPr P.1 hP fun h => bad.1 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      rw [if_neg hP, GlobalTheory.NormOneUnit.locK_unr ((ht.mu0 j).unr _ hg') (un x y c h1 h2), MonoidHom.inv_apply,
        Units.val_inv_eq_inv_val, map_inv₀, GlobalTheory.NormOneUnit.resChar_eq hξ (xi_tame hξ) P.1 c y x h1 h2.symm, Units.val_one, inv_one,
        one_mul]
end Mu
end GlobalTheory.KerT.RatLaw
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Mu
open Formalism.L2.Host (HChar ordF)
open GlobalTheory.CharVal (valuation_conjP)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ₀ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
theorem unr_off (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hξ : GlobalTheory.Mem.Col2.Reads σ₀ (mu : Chr X.F X.E X.K) ξ)
    {P : HeightOneSpectrum (𝓞 X.E)} (h : ¬ ∃ Q ∈ rowSG Pr sel mu, Q.asIdeal.under (𝓞 X.F) = (P.under (𝓞 X.F)).asIdeal) :
    (∀ k, ((Pr.g k : ℕ) : 𝓞 X.E) ∉ P.asIdeal) ∧ ξ.UnrAt P := by
  classical
  refine ⟨GlobalTheory.MuConj.g_notMem hPr P (fun a => h ⟨P, Finset.mem_union_left _ a, rfl⟩)
    fun a => h ⟨_, Finset.mem_union_left _ a, congrArg HeightOneSpectrum.asIdeal
      ((GlobalTheory.NormOneUnit.under_eq_iff hX.star_F hX.rankE (GlobalTheory.NormOneUnit.exists_star_ne hX) P _).2 (Or.inr rfl))⟩,
    xi_unr (sel := sel) hξ fun a => h ⟨_, Finset.mem_union_right _ a, hsel _⟩⟩
end Mu
end GlobalTheory.KerT.RatLaw
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory.NormOneUnit (locK_unr locK_tame exists_of_star_eq under_eq_iff)
namespace GlobalTheory.NormOneProd
variable {E : Type} [Field E] [NumberField E] [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
open Classical
theorem place_prod (hF : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (hr : Module.finrank F E = 2)
    (hc : ∃ a : E, star a ≠ a)
    (hu : ∀ P : HeightOneSpectrum (𝓞 E),
      ¬ (P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal ^ 2)
    {χ : HChar E} (hχ : χ.TrivOn F) (ht : ∀ P, χ.TameAt P) (hun : ∀ P, conjPrime₂ P = P → χ.UnrAt P)
    {x z : Eˣ} (hxz : (x : E) = z * star (x : E)) (P : HeightOneSpectrum (𝓞 E)) :
    ∏ Q ∈ aboveF (L := E) F (P.under (𝓞 F)), χ.locK Q x = χ.locK P z := by
  obtain ⟨k, hk⟩ := exists_val_eq (hu (conjPrime₂ P)) x
  set y : Eˣ := x / upF F k with hy
  have hy' : (y : E) = x / algebraMap F E k := Units.val_div_eq_div_val _ _
  have hyz : (y : E) = z * star (y : E) := by
    rw [hy', star_div₀, hF, ← mul_div_assoc, ← hxz]
  have h := hχ.1 (P.under (𝓞 F)) k
  rw [HChar.resFin_apply] at h
  have e1 : ∏ Q ∈ aboveF (L := E) F (P.under (𝓞 F)), χ.locK Q x = ∏ Q ∈ aboveF (L := E) F (P.under (𝓞 F)), χ.locK Q y := by
    simp only [hy, map_div, Finset.prod_div_distrib, h, div_one]
  have hab : aboveF (L := E) F (P.under (𝓞 F)) = {P, conjPrime₂ P} := by
    ext Q
    rw [GlobalTheory.Mem.ReadTwist.mem_above, Finset.mem_insert, Finset.mem_singleton]
    exact under_eq_iff hF hr hc P Q
  rw [e1, hab]
  by_cases hP : P = conjPrime₂ P
  · have h1 : P.valuation E (y : E) = 1 := hP ▸ hk
    have h2 : P.valuation E (z : E) = 1 := by
      have h3 := congrArg (P.valuation E) hyz
      rw [map_mul, ← valuation_conjP, hk, h1, mul_one] at h3
      exact h3.symm
    rw [← hP, Finset.pair_eq_singleton, Finset.prod_singleton, locK_unr (hun P hP.symm) h1, locK_unr (hun P hP.symm) h2]
  · have hs0 : star (y : E) ≠ 0 := star_ne_zero.2 y.ne_zero
    have h3 := split_unit hF hr hc hχ ht hP (y' := Units.mk0 _ hs0) rfl hk
    have e2 : y = z * Units.mk0 _ hs0 := Units.ext hyz
    rw [Finset.prod_pair hP, congrArg (χ.locK P) e2, map_mul, mul_assoc, h3, mul_one]
end GlobalTheory.NormOneProd
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory.NormOneUnit (locK_unr locK_tame exists_of_star_eq under_eq_iff)
namespace GlobalTheory.NormOneProd
variable {E : Type} [Field E] [NumberField E] [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
theorem inf_mul_prod : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (χ : Formalism.L2.Host.HChar E) (rep : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E)) (V : Finset (HeightOneSpectrum (𝓞 F))) (x z : Eˣ), (∀ y : F, star (algebraMap F E y) = algebraMap F E y) → Module.finrank F E = 2 → (∃ a : E, star a ≠ a) → (∀ P : HeightOneSpectrum (𝓞 E), ¬ (P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal ^ 2) → χ.TrivOn F → (∀ P, χ.TameAt P) → (∀ P, conjPrime₂ P = P → χ.UnrAt P) → (∀ v, (rep v).under (𝓞 F) = v) → (x : E) = z * star (x : E) → (∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ∉ V → χ.UnrAt P ∧ P.valuation E (x : E) = 1) → χ.inf x * ∏ v ∈ V, χ.locK (rep v) z = 1 := by
  intro F E _ _ _ _ _ _ χ rep V x z hF hr hc hu hχ ht hun hrep hxz hV
  classical
  have hm : ∀ P : HeightOneSpectrum (𝓞 E), P ∈ V.biUnion (aboveF (L := E) F) ↔ P.under (𝓞 F) ∈ V := fun P => by
    simp only [Finset.mem_biUnion, GlobalTheory.Mem.ReadTwist.mem_above, exists_eq_right']
  have h := GlobalTheory.HeckeProduct.productRule χ (V.biUnion (aboveF (L := E) F)) (fun P hP => (hV P fun e => hP ((hm P).2 e)).1) x
  have hfp : (∏ᶠ (P : HeightOneSpectrum (𝓞 E)) (_ : P ∉ V.biUnion (aboveF (L := E) F)), χ.val P ^ ordF P x) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun P => ?_
    by_cases hP : P ∈ V.biUnion (aboveF (L := E) F)
    · rw [finprod_eq_if, if_neg (not_not.2 hP)]
    rw [finprod_eq_if, if_pos hP, ordF, (hV P fun e => hP ((hm P).2 e)).2, WithZero.log_one, neg_zero, zpow_zero]
  have hpl : ∀ v ∈ V, ∏ Q ∈ aboveF (L := E) F v, χ.locK Q x = χ.locK (rep v) z := fun v _ => by
    have := place_prod hF hr hc hu hχ ht hun hxz (rep v)
    rwa [hrep] at this
  rw [hfp, mul_one, Finset.prod_biUnion, Finset.prod_congr rfl hpl] at h
  · exact h
  · intro v _ w _ hvw
    exact Finset.disjoint_left.2 fun P h1 h2 =>
      hvw ((GlobalTheory.Mem.ReadTwist.mem_above.1 h1).symm.trans (GlobalTheory.Mem.ReadTwist.mem_above.1 h2))
end GlobalTheory.NormOneProd
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.heckeChar_productFormula_normOne : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (χ : Formalism.L2.Host.HChar E) (rep : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E)) (V : Finset (HeightOneSpectrum (𝓞 F))) (x z : Eˣ), (∀ y : F, star (algebraMap F E y) = algebraMap F E y) → Module.finrank F E = 2 → (∃ a : E, star a ≠ a) → (∀ P : HeightOneSpectrum (𝓞 E), ¬ (P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal ^ 2) → χ.TrivOn F → (∀ P, χ.TameAt P) → (∀ P, conjPrime₂ P = P → χ.UnrAt P) → (∀ v, (rep v).under (𝓞 F) = v) → (x : E) = z * star (x : E) → (∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ∉ V → χ.UnrAt P ∧ P.valuation E (x : E) = 1) → χ.inf x * ∏ v ∈ V, χ.locK (rep v) z = 1 := by
  first | exact @GlobalTheory.NormOneProd.inf_mul_prod | exact GlobalTheory.NormOneProd.inf_mul_prod | (intros; apply GlobalTheory.NormOneProd.inf_mul_prod <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Mu
open Formalism.L2.Host (HChar ordF)
open GlobalTheory.CharVal (valuation_conjP)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ₀ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
theorem muProdLaw (hD : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (hsel : IsSel X sel) (u : Pr.Word) (hT : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S)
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
end Mu
end GlobalTheory.KerT.RatLaw
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.CocInt
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem cocycle_integral : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), X.Ok → A.δ ≠ 0 → LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N' → (∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y)) ∧ (∀ x : HomE X.E a b, x ∈ per A N N' ↔ ∀ y ∈ per A N N', ∃ n : ℤ, imH A x y = n) ∧ ∀ x y : HomE X.E a b, (∀ Q : HeightOneSpectrum (𝓞 X.E), ∃ k : X.E, k ≠ 0 ∧ k⁻¹ • x ∈ localization₂ Q.asIdeal (per A N N') ∧ star k • y ∈ localization₂ (conjPrime₂ Q).asIdeal (per A N N')) → ∃ n : ℤ, coc A x y = n := by
  intro X A a b N N' hX hδ hL
  have h1 : ∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y) := by
    intro r x y
    simp only [coc, imH, altE, hv_smul A hX, and_self]
  refine ⟨h1, mem_per_iff A hX hδ hL, fun x y h => ?_⟩
  let I : Ideal (𝓞 X.E) :=
    { carrier := {r | ∀ s : 𝓞 X.E, ∃ n : ℤ, coc A ((s * r) • x) y = n}
      zero_mem' := fun s => ⟨0, by simp [coc_zero_left]⟩
      add_mem' := fun {r r'} hr hr' s => by
        obtain ⟨n, hn⟩ := hr s
        obtain ⟨m, hm⟩ := hr' s
        exact ⟨n + m, by rw [mul_add, add_smul, coc_add_left, hn, hm, Int.cast_add]⟩
      smul_mem' := fun c r hr s => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hr _ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let Q : HeightOneSpectrum (𝓞 X.E) :=
      ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField X.E)⟩
    obtain ⟨k, hk, hx, hy⟩ := h Q
    obtain ⟨u, hu, hx⟩ := (mem_locP _ _ _).1 hx
    obtain ⟨v, hv, hy⟩ := (mem_locP _ _ _).1 hy
    have hmem : u * cO X.E v ∈ I := by
      intro s
      obtain ⟨n, hn⟩ := coc_int A hX hδ hL (Submodule.smul_mem _ s hx) hy
      refine ⟨n, ?_⟩
      rw [← hn]
      have e1 : (s * (u * cO X.E v)) • x = (star (algebraMap (𝓞 X.E) X.E v) * k) • (s • u • k⁻¹ • x) := by
        rw [← algebraMap_smul X.E s, ← algebraMap_smul X.E u, ← algebraMap_smul X.E (s * _), smul_smul, smul_smul, smul_smul,
          map_mul, map_mul, algebraMap_cO]
        congr 1
        field_simp
      rw [e1, (h1 _ _ _).1, star_mul', star_star, mul_smul, algebraMap_smul]
    rcases hM.isPrime.mem_or_mem (hle hmem) with h' | h'
    · exact hu h'
    · exact hv h'
  have : (1 : 𝓞 X.E) ∈ I := hI ▸ Submodule.mem_top
  simpa using this 1
end GlobalTheory.MomT.CocInt
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.heisenbergCocycleForm_integral_selfDual : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), X.Ok → A.δ ≠ 0 → LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N' → (∀ (r : X.E) (x y : HomE X.E a b), coc A (r • x) y = coc A x (star r • y) ∧ imH A (r • x) y = imH A x (star r • y)) ∧ (∀ x : HomE X.E a b, x ∈ per A N N' ↔ ∀ y ∈ per A N N', ∃ n : ℤ, imH A x y = n) ∧ ∀ x y : HomE X.E a b, (∀ Q : HeightOneSpectrum (𝓞 X.E), ∃ k : X.E, k ≠ 0 ∧ k⁻¹ • x ∈ localization₂ Q.asIdeal (per A N N') ∧ star k • y ∈ localization₂ (conjPrime₂ Q).asIdeal (per A N N')) → ∃ n : ℤ, coc A x y = n := by
  first | exact @GlobalTheory.MomT.CocInt.cocycle_integral | exact GlobalTheory.MomT.CocInt.cocycle_integral | (intros; apply GlobalTheory.MomT.CocInt.cocycle_integral <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem coc_int_twO (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') {c : ℕ} (hc : 0 < c)
    {e : HeightOneSpectrum (𝓞 X.E) → ℤ} (he : ∀ Q, e (conjPrime₂ Q) = -e Q) {x y : HomE X.E a b}
    (hx : x ∈ twist₂ (per A N N') c e) (hy : y ∈ twist₂ (per A N N') c e) : ∃ n : ℤ, coc A x y = n := by
  refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 x y fun Q => ⟨(c : X.E) ^ e Q, zpow_ne_zero _ (Nat.cast_ne_zero.2 hc.ne'),
    (mem_twO _ _ _ _).1 hx Q, ?_⟩
  have := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
  rwa [he, zpow_neg, inv_inv, ← star_natCast (R := X.E) c, ← star_zpow₀] at this
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Loc
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable [StarRing E]
theorem expS_cases (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (Q : HeightOneSpectrum (𝓞 E)) :
    (Q ∈ S ∧ expS S Q = 1 ∧ expS S (conjPrime₂ Q) = -1) ∨ (conjPrime₂ Q ∈ S ∧ expS S Q = -1 ∧ expS S (conjPrime₂ Q) = 1) ∨
      (expS S Q = 0 ∧ expS S (conjPrime₂ Q) = 0) := by
  by_cases h : Q ∈ S
  · left; simp [expS, h, hS Q h, conjP_conjP']
  · by_cases h' : conjPrime₂ Q ∈ S
    · right; left; simp [expS, h, h']
    · right; right; simp [expS, h, h', conjP_conjP']
end Loc
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem expS_conj (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (Q : HeightOneSpectrum (𝓞 X.E)) : expS S (conjPrime₂ Q) = -expS S Q := by
  rcases expS_cases S hS Q with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem two_lifts (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') (hS : ∀ P ∈ S, conjPrime₂ P ∉ S)
    {c c' D : ℕ} (hc : 0 < c) (hc' : 0 < c') (hD : 0 < D) {s t : HomE X.E a b}
    (hs : s ∈ halfAO S (per A N N') c') (ht : t ∈ halfAO S (per A N N') D)
    (h : ∀ P ∈ S, (c : X.E)⁻¹ • (t - s) ∈ localization₂ P.asIdeal (per A N N')) :
    t - s ∈ halfBO S (per A N N') c ∧ ∃ n : ℤ, coc A (-t) (t - s) = n := by
  have hs' := (mem_twO _ _ _ _).1 hs
  have ht' := (mem_twO _ _ _ _).1 ht
  constructor
  · refine (mem_twO _ _ _ _).2 fun Q => ?_
    have h1 := hs' Q
    have h2 := ht' Q
    rcases expS_cases S hS Q with ⟨hQ, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one]; exact h Q hQ
    · rw [e1, neg_neg, zpow_one] at h1 h2
      rw [e1, zpow_neg, inv_inv, zpow_one]
      exact nat_smul_mem (sub_mem (mem_of_inv_smul hD h2) (mem_of_inv_smul hc' h1)) c
    · rw [e1, neg_zero, zpow_zero] at h1 h2
      rw [e1, zpow_zero, smul_sub]
      exact sub_mem h2 h1
  · obtain ⟨n₁, h₁⟩ := coc_int_twO A hX hδ hL hD (fun Q => by rw [expS_conj hS]) ht ht
    obtain ⟨n₂, h₂⟩ : ∃ n : ℤ, coc A t s = n := by
      refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 t s fun Q => ?_
      have h1 := hs' Q
      have h2 := ht' Q
      have h3 := hs' (conjPrime₂ Q)
      have h4 := ht' (conjPrime₂ Q)
      rcases expS_cases S hS Q with ⟨hQ, e1, e2⟩ | ⟨hQ, e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, zpow_neg, inv_inv, zpow_one] at h1
        rw [e2, neg_neg, zpow_one] at h3
        refine ⟨(c' : X.E)⁻¹, inv_ne_zero (Nat.cast_ne_zero.2 hc'.ne'), ?_, ?_⟩
        · have := add_mem h1 (nat_smul_mem (mem_of_inv_smul hc (h Q hQ)) c')
          rwa [← smul_add, add_sub_cancel, ← inv_inv (c' : X.E)] at this
        · rwa [star_inv₀, star_natCast]
      · rw [e1, neg_neg, zpow_one] at h2
        rw [e2, zpow_neg, inv_inv, zpow_one] at h4
        refine ⟨(D : X.E), Nat.cast_ne_zero.2 hD.ne', h2, ?_⟩
        have := sub_mem h4 (nat_smul_mem (mem_of_inv_smul hc (h _ hQ)) D)
        rwa [← smul_sub, sub_sub_cancel, ← star_natCast (R := X.E) D] at this
      · rw [e1, neg_zero, zpow_zero] at h2
        rw [e2, neg_zero, zpow_zero, inv_one] at h3
        exact ⟨1, one_ne_zero, h2, by rwa [star_one]⟩
    exact ⟨n₂ - n₁, by rw [coc_neg_sub, h₁, h₂]; push_cast; ring⟩
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem volC_pos (hFG : A.AA.FG) (hAA : A.AA ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 X.E))) {N : Submodule (𝓞 X.E) (Sp X.E a)}
    {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : IsSdLat N) (hN' : IsSdLat N') : 0 < volC A.AA S N N' := by
  have s1 : IsSdLat (Formalism.L2.Col.stdLat X.E a) := ⟨stdLat_lattice, stdLat_unimodular⟩
  have s2 : IsSdLat (Formalism.L2.Col.stdLat X.E b) := ⟨stdLat_lattice, stdLat_unimodular⟩
  refine Finset.prod_pos fun P _ => div_pos ?_ ?_
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA hN hN' s1 s2 P))
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA s1 s2 hN hN' P))
end Main
end GlobalTheory.MomT.ThShape
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
namespace GlobalTheory.Mem.Col2.IndEq
theorem thInd_index : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (cA c : ℕ), X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → IsSdLat N → IsSdLat N' → 0 < cA → 0 < c → ∀ x ∈ divLat cA (homAt S N N'), ∀ t ∈ halfAO S (per A N N') (cA * c), t - x ∈ mulLat c (homAt S N N') → ∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (halfBO S (per A N N') c).toAddSubgroup R → A.thInd S N N' c x = fun z => (((halfBO S (per A N N') c).toAddSubgroup.relIndex ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) : ℕ) : ℂ)⁻¹ * Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) z := by
  intro X A a b S N N' cA c hX ⟨hδ, hT, hS, hU, hFG, hLa⟩ hAA hN hN' hcA hc
  obtain ⟨hfix, hL⟩ := hLa N N' hN hN'
  obtain ⟨-, -, hidx, hloc⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hAA hN hN'
  have hinj := embH_injective A (a := a) (b := b) hδ hT
  have hc0 : (c : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hBB : ∀ x ∈ halfBO S (per A N N') c, ∀ y ∈ halfBO S (per A N N') c, ∃ n : ℤ, coc A x y = n :=
    fun x hx y hy => coc_int_twO A hX hδ hL hc (expS_conj hS) hx hy

  have hBM : (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ≠ 0 := by
    intro h0
    refine hidx (c : 𝓞 X.E) (Nat.cast_ne_zero.2 hc.ne') (AddSubgroup.relIndex_eq_zero_of_le_left ?_ h0)
    rintro _ ⟨m, hm, rfl⟩
    refine (ThShape.mem_twO _ _ _ _).2 fun Q => mem_loc_self Q ?_
    change _ • (((c : 𝓞 X.E) : X.E) • m) ∈ _
    rw [show ((c : 𝓞 X.E) : X.E) = (c : X.E) from map_natCast (algebraMap (𝓞 X.E) X.E) c]
    rcases expS_cases S hS Q with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one, inv_smul_smul₀ hc0]; exact hm
    · rw [e1, zpow_neg, inv_inv, zpow_one]; exact nat_smul_mem (nat_smul_mem hm c) c
    · rw [e1, zpow_zero, inv_one, one_smul]; exact nat_smul_mem hm c
  have hdvd := relIndex_dvd_of_le (halfBO S (per A N N') c).toAddSubgroup
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) (per A N N').toAddSubgroup inf_le_left
  set n := (halfBO S (per A N N') c).toAddSubgroup.relIndex
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) with hn
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hBM hdvd
  intro x hx t ht htx R hR

  obtain ⟨RA, hRA⟩ := (GlobalTheory.RepsMod.reps_facts _).1 _ _ hn0
  have hRA' := reps_map _ hinj hRA
  rw [AddSubgroup.map_inf _ _ _ hinj] at hRA'
  have hSA : IsReps (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (repsOf _ _) := repsOf_spec ⟨_, hRA'⟩
  have hcard : (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)).card = n := by
    rw [(GlobalTheory.RepsMod.reps_facts _).2.1 _ _ _ hSA, hn, ← AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
      AddSubgroup.map_inf _ _ _ hinj]
    rfl
  have hR' : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) _ := reps_map _ hinj hR
  have hSB : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (repsOf _ _) :=
    repsOf_spec ⟨_, hR'⟩

  have hinv : ∀ y ∈ (halfBO S (per A N N') c).toAddSubgroup, ∀ l ∈ (per A N N').toAddSubgroup,
      l ∈ (halfBO S (per A N N') c).toAddSubgroup → Wx A (y + l) (A.e a b N N') = Wx A y (A.e a b N N') := by
    intro y hy l hl hl'
    rw [← Wx_mul A (hBB y hy l hl')]
    congr 1
    funext z
    exact hfix _ ⟨l, hl, rfl⟩ z
  have hshift : ∀ u ∈ halfBO S (per A N N') c, Wx A u (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) =
      fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    intro u hu
    rw [Wx_sum]
    funext z
    rw [sum_reps_eq (fun y => Wx A y (A.e a b N N') z) hR (reps_shift hR hu)
      (fun y hy l hl hl' => by rw [hinv y hy l hl hl']), Finset.sum_map]
    exact Finset.sum_congr rfl fun y hy => by rw [Wx_mul A (hBB u hu y (hR.1 y hy))]; rfl

  have hxi : xiS (HV A.sc) (alV A.d A.sc) (volC A.AA S N N')
      (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (indL (BC (X.embC A.σ₀) A.δ A.AA S N N' c)) (A.e a b N N') =
      fun z => ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ)⁻¹ * (((volC A.AA S N N' : ℝ) : ℂ) / (n : ℂ)) *
        ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    funext z
    have e1 : ∑ y ∈ R, Wx A y (A.e a b N N') z =
        ∑ v ∈ repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c),
          alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z := by
      rw [sum_reps_eq (fun v => alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z) hSB hR' ?_, Finset.sum_map]
      · rfl
      · rintro _ ⟨y, hy, rfl⟩ _ ⟨l, hl, rfl⟩ ⟨l', hl', e⟩
        obtain rfl := hinj e
        rw [← map_add]
        exact congrFun (hinv y hy l' hl hl') z
    rw [e1, Finset.mul_sum, xiS, sumU]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := hSB.1 v hv
    rw [hatS_ind _ _ hSA, hcard, mul_assoc]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨n₁, h₁⟩ := hBB u hu y hy
    obtain ⟨n₂, h₂⟩ := hBB y hy u hu
    exact ((GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.2.2.2.1 y u).2
      ⟨n₁ - n₂, by rw [(GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.1, h₁, h₂]; push_cast; ring⟩

  have hlift : A.IsLift S N N' c x (A.liftW S N N' c x) :=
    Classical.epsilon_spec (p := A.IsLift S N N' c x) ⟨t, ⟨cA * c, Nat.mul_pos hcA hc, ht⟩, htx⟩
  obtain ⟨⟨c', hc', hs⟩, hsx⟩ := hlift
  set s := A.liftW S N N' c x with hs_def
  obtain ⟨hB, hcoc⟩ := two_lifts A hX hδ hL hS hc hc' (Nat.mul_pos hcA hc) hs ht (by
    intro P hP
    obtain ⟨h, hh, e⟩ := sub_mem htx hsx
    have e' : t - s = (c : X.E) • h := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (𝓞 X.E), ← sub_sub_sub_cancel_right t s x]
      exact e.symm
    rw [e', inv_smul_smul₀ hc0]
    exact (hloc P (hU P hP) h).2 (hh P hP))
  have hW : Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) = Wx A (-s) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) := by
    conv_lhs => rw [← hshift _ hB, Wx_mul A hcoc]
    congr 1
    abel
  rw [hW]
  funext z
  have hv := volC_pos A hFG hAA S hN hN'
  have hsq : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) * ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) = (volC A.AA S N N' : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv.le]
  have hsq0 : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  have hα : alV A.d A.sc (emb A (-s)) = alV A.d A.sc (embH (X.embC A.σ₀) A.δ s) := by
    simp [emb, alV, alphaQ, Formalism.L2.Th1.H.qOf]
  have hem : emb A (-s) = -embH (X.embC A.σ₀) A.δ s := map_neg _ _
  rw [Amb.thInd, xiInd, ← hs_def, hxi, Wx]
  simp only [hα]
  rw [hem, opU, opU, ← hsq]
  field_simp
end GlobalTheory.Mem.Col2.IndEq
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
namespace GlobalTheory.Mem.Col2.IndEq
theorem thIndEq_of_vacEq : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (M : ℕ),
    X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → 0 < M → VacEq A a b → A.ThIndEq a b S M := by
  intro X A a b S M hX hL hAA hM hV γ γ' N N' c x ⟨hN, hN', hc, _, hx⟩ z
  have hgN : IsSdLat (gmap γ.1 N) := ⟨gmap_lattice _ _ hN.1, by rw [IsUnimodular, dual_gmap _ γ.2, hN.2]⟩
  have hgN' : IsSdLat (gmap γ'.1 N') := ⟨gmap_lattice _ _ hN'.1, by rw [IsUnimodular, dual_gmap _ γ'.2, hN'.2]⟩
  obtain ⟨t, ht, htx⟩ := exists_lift_halfAO X A a b S N N' M c hL.2.2.2.2.1 hAA hL.2.2.1 hL.2.2.2.1 hN hN' hM hc x hx
  obtain ⟨R, hR⟩ := GlobalTheory.RepsMod.exists_reps _ _ (index_per_ne_zero A hL hN hN' hc)
  have hinj : Function.Injective (conjH γ.1 γ'.1).toLinearMap.toAddMonoidHom := (conjH γ.1 γ'.1).injective
  have hP : per A (gmap γ.1 N) (gmap γ'.1 N') = gmap (conjH γ.1 γ'.1) (per A N N') := perO_gmap _ _ _ _ _
  have hA : ∀ k, halfAO S (per A (gmap γ.1 N) (gmap γ'.1 N')) k = gmap (conjH γ.1 γ'.1) (halfAO S (per A N N') k) :=
    fun k => by rw [hP, halfAO, twO_gmap]; rfl
  have hB : halfBO S (per A (gmap γ.1 N) (gmap γ'.1 N')) c = gmap (conjH γ.1 γ'.1) (halfBO S (per A N N') c) := by
    rw [hP, halfBO, twO_gmap]; rfl
  have h1 := thInd_index X A a b S N N' M c hX hL hAA hN hN' hM hc x hx t ht htx R hR
  have h2 := thInd_index X A a b S _ _ M c hX hL hAA hgN hgN' hM hc (conjH γ.1 γ'.1 x)
    ((divLat_gmap_iff S M γ.1 γ'.1 N N' x).2 hx) (conjH γ.1 γ'.1 t) (by rw [hA, apply_mem_gmap]; exact ht)
    (by
      obtain ⟨h, hh, e⟩ := htx
      refine ⟨conjH γ.1 γ'.1 h, (homAt_gmap_iff S γ.1 γ'.1 N N' h).2 hh, ?_⟩
      rw [← map_sub, ← e]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, map_nsmul])
    (R.map ⟨_, hinj⟩) (by rw [hB, hP]; exact reps_map _ hinj hR)
  rw [← conjH_apply, h1, h2, hA, hB, hP]
  simp only [gmap_toAddSubgroup]
  rw [← AddSubgroup.map_inf _ _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj, ← map_neg, ← Wx_pull A hX γ γ']
  congr 2
  funext v
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Wx_pull A hX γ γ', funext (hV γ γ' N N' hN hN')]
  rfl
end GlobalTheory.Mem.Col2.IndEq
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
theorem sd_lat (hok : s.Ok) {n : ℕ} {N : Submodule (𝓞 X.E) (Sp X.E n)} (hN : IsSdLat N) :
    (letI := D.host.cmStar; IsSDLat D.host.E n (s.lat N)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hN.1.fg
    have h : s.lat N = Submodule.span (𝓞 D.host.E) (vec s '' (S : Set (Sp X.E n))) := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        exact vec_span s _ (by rw [hS]; exact hx)
      · refine Submodule.span_mono (Set.image_mono ?_)
        rw [← hS]
        exact Submodule.subset_span
    rw [h]
    exact Submodule.fg_span (S.finite_toSet.image _)
  · rw [eq_top_iff]
    intro y _
    have h1 : (fun i => s.iE.symm (y i) : Sp X.E n) ∈ Submodule.span X.E (N : Set (Sp X.E n)) := by
      rw [hN.1.span_eq_top]; trivial
    have h2 := vec_spanE s _ h1
    rw [vec_surj s] at h2
    exact Submodule.span_mono (fun z hz => Submodule.subset_span hz) h2
  · intro y
    constructor
    · intro hy x hx
      obtain ⟨y₀, hy₀, rfl⟩ := (mem_lat s N y).1 hy
      obtain ⟨x₀, hx₀, rfl⟩ := (mem_lat s N x).1 hx
      rw [stdH_vec s hok, int_iff s]
      have h1 : y₀ ∈ dual (hStd X.E n) N := by rw [hN.2]; exact hy₀
      exact Submodule.mem_one.1 ((mem_dual N y₀).1 h1 x₀ hx₀)
    · intro h
      refine (mem_lat s N y).2 ⟨fun i => s.iE.symm (y i), ?_, vec_surj s y⟩
      have hd : IsUnimodular (hStd X.E n) N := hN.2
      unfold IsUnimodular at hd
      rw [← hd, mem_dual]
      intro x₀ hx₀
      have h1 := h (vec s x₀) ((mem_lat s N _).2 ⟨x₀, hx₀, rfl⟩)
      rw [← vec_surj s y, stdH_vec s hok, int_iff s] at h1
      exact Submodule.mem_one.2 h1
end GlobalTheory.Mem.Col2.JetEx.VacEqPf
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
theorem vacEq_ambOf : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), s.Ok → B.EqP χ → Even a → Even b → VacEq (ambOf s B χ cD) a b := by
  intro D X s cc δ B χ cD a b hok hE ha hb γ γ' N N' hN hN' z
  letI := D.host.cmStar
  have h := hE.1 a b ⟨s.lat N, sd_lat s hok hN⟩ ⟨s.lat N', sd_lat s hok hN'⟩ ha hb
    ⟨matOf s γ.1, matOf_unitary s hok γ⟩ ⟨matOf s γ'.1, matOf_unitary s hok γ'⟩
  have h1 := smulLat_matOf s γ.1 N
  have h2 := smulLat_matOf s γ'.1 N'
  show B.eNat χ a b (s.lat (gmap γ.1 N)) (s.lat (gmap γ'.1 N')) (fun τ => z (s.iT.symm τ)) =
    B.eNat χ a b (s.lat N) (s.lat N') (fun τ => (ambOf s B χ cD : Amb X).pullV a b γ.1 γ'.1 z (s.iT.symm τ))
  rw [← h1, ← h2]
  refine (congrFun h _).symm.trans ?_
  show B.eNat χ a b (s.lat N) (s.lat N') _ = _
  congr 1
  funext τ i j
  show ∑ l, (∑ k, star (TaylorLogMetric.embT D τ (s.iE (γ'.1 (Pi.single i 1) k))) * z (s.iT.symm τ) k l) * TaylorLogMetric.embT D τ (s.iE (γ.1 (Pi.single j 1) l)) =
    ∑ k : Fin b, ∑ l : Fin a, s.σ₀ (X.emb (s.iT.symm τ) (γ'.1.symm (Pi.single k 1) i)) * z (s.iT.symm τ) k l *
      s.σ₀ (X.emb (s.iT.symm τ) (γ.1 (Pi.single j 1) l))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hok.1, hok.1, Equiv.apply_symm_apply, symm_single, hok.2,
    show ∀ x, TaylorLogMetric.embT D τ (D.host.conj x) = starRingEnd ℂ (TaylorLogMetric.embT D τ x) from
      D.host.conjE_apply (TaylorLogMetric.embT D τ)]
  rfl
end GlobalTheory.Mem.Col2.JetEx.VacEqPf
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove
  GlobalTheory.ThetaMove.SeamMoves Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
noncomputable section
namespace GlobalTheory.ThetaMove.LatticeFacts
theorem latAll {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : B.LatAll := by
  have h0 : δ ≠ 0 := delta_ne_zero B
  refine ⟨fun N N' L L' hA => ⟨?_, fun x _ => al_sign D _ x, ?_⟩, fun N N' L₁ L₁' L₂ L₂' h₁ h₂ =>
    ⟨IO.La_index_ne_zero cc hcc δ L₁ L₂ L₁' L₂' h₁ h₂, IO.La_index_ne_zero cc hcc δ L₂ L₁ L₂' L₁' h₂ h₁⟩⟩
  · have hI := hermitian_form_integral_values D cc hcc δ hδ h0 N N' L L' hA
    apply le_antisymm
    · intro v hv
      exact self_dual_lattice D cc hcc δ hδ h0 N N' L L' hA v (fun y hy => hv y hy)
    · intro v hv y hy
      obtain ⟨a, b, -, hab⟩ := hI v hv y hy
      refine ⟨b, ?_⟩
      show (TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) v y).im = (b : ℝ)
      rw [hab]; simp
  · intro x hx y hy
    have hI := hermitian_form_integral_values D cc hcc δ hδ h0 N N' L L' hA
    have hs := IO.semiChar_of_HfInt _ hI x hx y hy
    obtain ⟨a, b, -, hab⟩ := hI x hx y hy
    have him : (TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) x y).im = (b : ℝ) := by rw [hab]; simp
    rw [hs]
    congr 1
    show Complex.exp (-((Real.pi : ℂ) * Complex.I * (((TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) x y).im : ℝ) : ℂ)))
      = Complex.exp ((Real.pi : ℂ) * Complex.I * (((TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) x y).im : ℝ) : ℂ))
    rw [him]; exact (exp_pi_int b).symm
end GlobalTheory.ThetaMove.LatticeFacts
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove
  GlobalTheory.ThetaMove.SeamMoves Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
noncomputable section
namespace GlobalTheory.ThetaMove.LatticeFacts
theorem laHyp_and_eSmooth : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.VecP χ → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ ∧ (ambOf s B χ cD).ESmooth a b := by
  intro D X s cc δ B χ cD a b hX hs hcc hδ hV ha hb
  have hL := latAll B hcc hδ
  obtain ⟨hsd, hlam⟩ := GlobalTheory.PeriodTransport.seam_lattices X D s cc δ B χ cD hs
  have hq := qIntAll_of_latAll D cc δ B hL
  have hadm : ∀ (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), IsSdLat N → IsSdLat N' →
      TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') := fun N N' h h' => ⟨ha, hb, hsd _ _ h, hsd _ _ h'⟩
  refine ⟨⟨delta_ne_zero B, Fintype.card_pos_iff.1 hX.f_pos, by simp, fun P hP => absurd hP (Finset.notMem_empty P),
    aa_fg s B χ cD, fun N N' h h' => ?_⟩, fun N N' h h' k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (Transport.inter_transport _ _ (reidx s a b) (Formalism.L2.Ker.HV (ambOf s B χ cD).sc)
      (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (alV (ambOf s B χ cD).d (ambOf s B χ cD).sc) (TaylorLogMetric.al D B.tor)
      (lam (ambOf s B χ cD) N N') (lam (ambOf s B χ cD) N N') (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N'))
      (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')) 0 (form_reidx s _ a b) (hlam a b N N') (hlam a b N N')
      (fun x hx => by
        obtain ⟨m, hm⟩ := hq a b _ _ (hadm N N' h h') (reidx s a b x) ((hlam a b N N' x).1 hx)
        exact alV_eq s B x hm)
      (isHerm_formV _ _ _ _) (hL.1 a b _ _ (hadm N N' h h')).1 (hL.1 a b _ _ (hadm N N' h h')).2).1
    exact ⟨h3 (B.eNat χ a b (s.lat N) (s.lat N')) (hV a b _ _ (hadm N N' h h')).1.2, h1, h2⟩
  · have hd : ContDiff ℂ (k : WithTop ℕ∞) (B.eNat χ a b (s.lat N) (s.lat N')) :=
      GlobalTheory.SCV.contDiff_of_differentiable (hV a b _ _ (hadm N N' h h')).1.1 _
    exact hd.comp (reidx s a b).toLinearMap.toContinuousLinearMap.contDiff
end GlobalTheory.ThetaMove.LatticeFacts
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normalisedFamily_latticeHyp_and_smooth : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.VecP χ → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ ∧ (ambOf s B χ cD).ESmooth a b := by
  first | exact @GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth | exact GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth | (intros; apply GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
theorem ratStep : ∀ (Z : Dat) (H : D7) (s : Seam H Z.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (B : Base H cc δ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ) (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S) (cst : LocCst Z.X (rowSG Z.Pr sel mu)) (u : Z.Pr.Word) (i : ℕ), i < Z.R.m → Hyp Z s cc δ χ cD sel S mu cst u → B.EqP χ → B.VecP χ → MuqTie Z.Ch sel mu cst → (∀ N N' c x, InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c N N' x → ∀ m : DVar Z.X.Tau (Z.R.N i) (Z.R.N (i + 1)) →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu (Z.W.lamTrue u i) (nuLast Z.W u i) τ) → ∃ k : Z.X.K, (ambOf s B χ cD).σ₀ k = ((ambOf s B χ cD).chiF _ _ N N')⁻¹ * jetC (ambOf s B χ cD).cD ((ambOf s B χ cD).thInd (Sall sel mu u) N N' c x) m) → RatStep Z.W Z.Ch sel mu cst (ambOf s B χ cD) u i (i + 1) := by
  intro Z H s cc δ B χ cD sel S mu cst u i hi h hE hv _ hJ γ γ' N fr N' fr' c x hR
  obtain ⟨hs, hσ, hcc, hδ, hχ, -⟩ := h.ana
  obtain ⟨m0, eta, ht, hc⟩ := h.tied
  have hX := h.ok.fields
  have hPr := h.ok.primes
  have ea := even_rank Z.R i
  have eb := even_rank Z.R (i + 1)
  obtain ⟨hL, hsm⟩ := GlobalTheory.T.normalisedFamily_latticeHyp_and_smooth H Z.X s cc δ B χ cD _ _ hX hs hcc hδ hv ea eb
  have bad := GlobalTheory.ThetaMove.BadPrimes.bad_primes Z.X Z.Pr sel S mu u hX hPr h.isSel h.T_mem h.g_mem
  have hL' : (ambOf s B χ cD).LaHyp (Z.R.N i) (Z.R.N (i + 1)) (Sall sel mu u) :=
    ⟨hL.1, hL.2.1, fun P hP => (bad P hP).1, fun P hP =>
      GlobalTheory.PeriodIdealUnit.locP_AA_eq_one Z.X H s cc δ B χ cD P (bad P hP).2.1 (bad P hP).2.2.1 (h.cop P hP), hL.2.2.2.2⟩
  have hth := GlobalTheory.Mem.Col2.IndEq.thIndEq_of_vacEq Z.X _ _ _ _ _ hX hL' (GlobalTheory.ThetaMove.SeamMoves.aa_ne_bot s B χ cD hcc.1)
    (modulus_pos sel mu cst u (hPr.T_prime u).pos)
    (GlobalTheory.Mem.Col2.JetEx.VacEqPf.vacEq_ambOf H Z.X s cc δ B χ cD _ _ hs hE ea eb) γ γ' N N' c x hR
  have hchi := GlobalTheory.Mem.Col2.ChiFacLaw.chiLaw_ambOf H Z.X s cc δ B χ cD (Z.R.N i) (Z.R.N (i + 1)) hs hχ γ γ' N N' hR.1 hR.2.1
  have hG := indSmooth_of _ _ _ _ _ hsm N N' c x hR
  set A := ambOf s B χ cD with hA
  have hgN : IsSdLat (gmap γ.1 N) := ⟨gmap_lattice _ _ hR.1.1, by rw [IsUnimodular, dual_gmap _ γ.2, hR.1.2]⟩
  have hgN' : IsSdLat (gmap γ'.1 N') := ⟨gmap_lattice _ _ hR.2.1.1, by rw [IsUnimodular, dual_gmap _ γ'.2, hR.2.1.2]⟩
  have hR' : InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c (gmap γ.1 N) (gmap γ'.1 N')
      (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) :=
    ⟨hgN, hgN', hR.2.2.1, hR.2.2.2.1, (divLat_gmap_iff _ _ _ _ _ _ _).2 hR.2.2.2.2⟩
  choose ez hez using fun τ => (Z.W.hc u τ).e_int ⟨i, hi⟩
  have hez' : ∀ τ, (Z.W.row τ).e ⟨i, hi⟩ = ez τ := fun τ => by rw [← h.ok.wts.hc_row u τ]; exact hez τ
  have hmu := fun n => muProdLaw h.ok.fieldsConditions hPr h.isSel u h.T_mem h.g_mem ht hc ⟨i, hi⟩ ez hez' n
  have hV : JetInVV Z.X.K (Z.W.lamTrue u i) (Z.W.lamTrue u (i + 1)) (nuLast Z.W u i) := by
    have := GlobalTheory.GO.ChSrc.jetInVV_trueWt (Z.W.hc u) hi
    rwa [GlobalTheory.GO.ChSrc.nuEnd_eq Z.W u hi, GlobalTheory.GO.ChSrc.trueWt_eq, GlobalTheory.GO.ChSrc.trueWt_eq] at this
  have h₁ := hJ _ _ _ _ hR'
  rw [funext hth] at h₁
  set d : Z.X.Tau → Z.X.K := fun τ => Z.X.emb τ ((LinearEquiv.det γ.1 : Z.X.Eˣ) : Z.X.E) with hd
  set d' : Z.X.Tau → Z.X.K := fun τ => Z.X.emb τ ((LinearEquiv.det γ'.1 : Z.X.Eˣ) : Z.X.E) with hd'
  have d0 : ∀ τ, d τ ≠ 0 := fun τ => (map_ne_zero _).2 (Units.ne_zero _)
  have d0' : ∀ τ, d' τ ≠ 0 := fun τ => (map_ne_zero _).2 (Units.ne_zero _)
  have key := jetOp_pull A _ _ _ hV γ γ' _ hG _ (A.chiF _ _ N N')⁻¹
    ((∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) * ∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) (by
      rw [hchi, mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, Finset.prod_zpow, Finset.prod_zpow, map_mul, map_zpow₀,
        map_zpow₀, map_prod, map_prod]
      rfl) h₁ (hJ _ _ _ _ hR)
  unfold stepT thDistC Amb.jetK
  rw [if_pos hR'.2.2.2, if_pos hR.2.2.2, funext hth, key, hmu _ γ N fr hR.1, hmu _ γ' N' fr' hR.2.1, smul_smul,
    LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  have e1 : (∏ τ, d τ ^ (-ez τ)) * (∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) *
      ∏ τ, d τ ^ ((nuLast Z.W u i τ : ℤ) - (Z.W.lamTrue u i τ).detShift) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [(weights Z.W u hi τ (hez τ)).1, ← zpow_add₀ (d0 τ), ← zpow_add₀ (d0 τ)]
    ring_nf
    exact zpow_zero _
  have e2 : (∏ τ, d' τ ^ (-ez τ))⁻¹ * (∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) *
      ∏ τ, d' τ ^ (Z.W.lamTrue u (i + 1) τ).detShift = 1 := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [(weights Z.W u hi τ (hez τ)).2, ← zpow_neg, ← zpow_add₀ (d0' τ), ← zpow_add₀ (d0' τ)]
    ring_nf
    exact zpow_zero _
  rw [mul_inv]
  generalize muInvDet sel _ _ _ N fr = p
  generalize (muInvDet sel _ _ _ N' fr')⁻¹ = p'
  calc _ = ((∏ τ, d τ ^ (-ez τ)) * (∏ τ, d τ ^ ((Z.R.N (i + 1) / 2 : ℕ) : ℤ)) *
      ∏ τ, d τ ^ ((nuLast Z.W u i τ : ℤ) - (Z.W.lamTrue u i τ).detShift)) * ((∏ τ, d' τ ^ (-ez τ))⁻¹ *
        (∏ τ, d' τ ^ (-((Z.R.N i / 2 : ℕ) : ℤ))) * ∏ τ, d' τ ^ (Z.W.lamTrue u (i + 1) τ).detShift) * (p * p') := by ring
    _ = _ := by rw [e1, e2, one_mul, one_mul]
end GlobalTheory.KerT.RatLaw
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
set_option maxHeartbeats 1000000
theorem solution : ∀ (Z : Dat) (H : D7) (s : Seam H Z.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (B : Base H cc δ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ) (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S) (cst : LocCst Z.X (rowSG Z.Pr sel mu)) (u : Z.Pr.Word) (i : ℕ), i < Z.R.m → Hyp Z s cc δ χ cD sel S mu cst u → B.EqP χ → B.VecP χ → MuqTie Z.Ch sel mu cst → (∀ N N' c x, InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c N N' x → ∀ m : DVar Z.X.Tau (Z.R.N i) (Z.R.N (i + 1)) →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu (Z.W.lamTrue u i) (nuLast Z.W u i) τ) → ∃ k : Z.X.K, (ambOf s B χ cD).σ₀ k = ((ambOf s B χ cD).chiF _ _ N N')⁻¹ * jetC (ambOf s B χ cD).cD ((ambOf s B χ cD).thInd (Sall sel mu u) N N' c x) m) → RatStep Z.W Z.Ch sel mu cst (ambOf s B χ cD) u i (i + 1) := by
  first | exact @GlobalTheory.KerT.RatLaw.ratStep | exact GlobalTheory.KerT.RatLaw.ratStep | (intros; apply GlobalTheory.KerT.RatLaw.ratStep <;> assumption)
