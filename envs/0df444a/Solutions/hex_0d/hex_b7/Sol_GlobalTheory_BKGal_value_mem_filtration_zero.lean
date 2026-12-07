-- Prove2me | solution 1 for GlobalTheory.BKGal.value_mem_filtration_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:12:33.161656+00:00
-- url     : https://prove2.me/submissions/0505ce4d-50d4-46c2-9fde-26f2f972dd1f

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMuPowSmulFrobeniusMemAinfStatement
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValueMemFiltrationZeroTame
import Theorems.hex_69.hex_11.Thm_GlobalTheory_BKGal_ValueFil_toB_tmul_pt
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_BKGal_ValueFil_isUnit_aDp_of_theta
import Theorems.hex_b1.hex_e1.Thm_P2M_GlobalTheory_BKGal_ValueFil___mem_filZero_of_mul_99ea2d144535
import Theorems.hex_35.hex_35.Thm_P2M_GlobalTheory_BKGal_ValueFil_theta__A_ne_zero_15fdbec8695b
import Theorems.hex_0f.hex_a6.Thm_GlobalTheory_BKGal_ValueFil_TWincl_smul
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_BKGal_ValueFil_TWact_smul
import Theorems.hex_cd.hex_2d.Thm_GlobalTheory_BKGal_ValueFil_TWact_TWincl
import Theorems.hex_8f.hex_3b.Thm_GlobalTheory_BKGal_ValueFil_smul_TWincl_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_51.hex_c1.Thm_GlobalTheory_BKGal_inclL_smul_coord
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_1a.hex_15.Thm_GlobalTheory_MemLoc_Model_mu_eq
import Theorems.hex_db.hex_85.Thm_GlobalTheory_MemLoc_TFil_isUnit_mu
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_MemLoc_TFil_mu_eq
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_RingIface_aB_alg
import Theorems.hex_cd.hex_a7.Thm_GlobalTheory_T_breuilKisin_lattice_exponents_ainf_comparison
import Theorems.hex_54.hex_df.Thm_GlobalTheory_T_breuilKisin_mu_pow_smul_frobenius_mem_ainf
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.BKGal.ValueFil
namespace GlobalTheory.BKGal
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e), l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (η H : ℕ) (D : BKDat O K l e a ι η H) (T : LocLat (Gl l) ℚ_[l] K O) (R : GalDat t ϖ (sQ l) D T), ∀ y ∈ D.Y, ∀ (hy : y ∈ ME D.toPhiMod) (m₀ : ι → OW l O), phiW t ϖ D.toPhiMod m₀ - m₀ = toW t ϖ D.toPhiMod ⟨y, hy⟩ → ∃ b₁, IsCrisVal t ϖ D.toPhiMod R.jB m₀ b₁ ∧ ∀ g : Gl l, sQ l g ∈ GK (ϖ.field a) → ∀ C : GlobalTheory.MemLoc.Core l, actB (sQ l) T g b₁ - b₁ ∈ Submodule.span O {w : TW (OB l O) T | ∃ (β : Per.Bcris l) (x : ↥T.L.T), C.ι β ∈ Per.FilD l 0 ∧ w = ((1 : O) ⊗ₜ[ℤ_[l]] β) ⊗ₜ[O] x} := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ _ t ϖ hl2 ι _ _ η H D T R y hyY hy m₀ h1

  obtain ⟨ζ, ε, h0, -, hz1, hr⟩ := GlobalTheory.MemLoc.exists_zeta_eps l
  have he : ε.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [h0, map_one] at this
    exact this)
  have hE : GlobalTheory.MemLoc.IsEps ε := ⟨he, fun hh => hz1 (by
    apply (algebraMap (Om l) ℂ_[l]).injective
    rw [← hr 1, map_one]
    exact congrArg Subtype.val hh)⟩
  have hδl : ((frobeniusEquiv (Per.Fl l) l).symm ε) ^ l = ε := by
    rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  have hEps : IsEps ε := ⟨he, _, hδl, hE.2⟩
  set δ := (frobeniusEquiv (Per.Fl l) l).symm ε with hδ

  obtain ⟨hMA, -⟩ := GlobalTheory.T.breuilKisin_mu_pow_smul_frobenius_mem_ainf l a e O K t ϖ ι D.toPhiMod T R.I η H D.upper D.lower ε δ hEps hδl
    ⟨y, hy⟩ hyY.1 m₀ h1
  obtain ⟨-, hK2, hK3, -⟩ := GlobalTheory.T.breuilKisin_lattice_exponents_ainf_comparison l a e O K t ϖ ι D.toPhiMod T R.I η H D.upper D.lower ε δ hEps hδl
  obtain ⟨z, hz⟩ := hK2 _ hMA

  have hLA : ∀ (c : OA l O) {v : ι → OW l O}, v ∈ LA t ϖ D.toPhiMod → inclO l O c • v ∈ LA t ϖ D.toPhiMod := by
    rintro c _ ⟨d, rfl⟩
    exact ⟨fun i => c * d i, inclL_smul_coord t ϖ D.toPhiMod c d⟩
  have hT : ∀ z' : TW (OA l O) T, inclO l O (1 ⊗ₜ (muOf ε ^ H)) • R.I.j.symm (TWincl (inclO l O) T z') ∈
      LA t ϖ D.toPhiMod := by
    intro z'
    induction z' using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]; exact zero_mem _
    | tmul c x =>
      have e1 : TWincl (inclO l O) T (c ⊗ₜ[O] x) = inclO l O c • ((1 : OW l O) ⊗ₜ[O] x) := by
        rw [smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [e1, map_smul, smul_comm]
      exact hLA c (hK3 x)
    | add c c' hc hc' => rw [map_add, map_add, smul_add]; exact add_mem hc hc'
  obtain ⟨cc, hcc⟩ := hT z
  rw [← hz, LinearEquiv.symm_apply_apply] at hcc

  have hB := R.cmp cc ((1 ⊗ₜ (muOf ε ^ H) : OA l O) • z) (by
    rw [hcc, map_smul, hz, TWincl_smul])
  rw [TWincl_smul] at hB

  have hμu : IsUnit (Per.aB l (muOf ε)) := by
    rw [GlobalTheory.RingIface.aB_alg]
    exact GlobalTheory.MemLoc.TFil.isUnit_mu hE
  have hνu : IsUnit (Per.aB l (muOf δ)) := by
    have e2 : Per.aB l (muOf ε) = Per.aB l (GlobalTheory.MemLoc.xi ε) * Per.aB l (muOf δ) := by
      rw [← map_mul]
      exact congrArg (Per.aB l) (GlobalTheory.MemLoc.TFil.mu_eq ε)
    rw [e2] at hμu
    exact isUnit_of_mul_isUnit_right hμu
  have hθν : (Per.θ l (muOf δ) : ℂ_[l]) ≠ 0 := by
    change (Per.θ l (Per.tm δ - 1) : ℂ_[l]) ≠ 0
    rw [map_sub, map_one, WittVector.fontaineTheta_teichmuller]
    intro h
    apply hE.2
    rw [← sub_eq_zero]
    exact Subtype.ext h
  set n := η + (H + η) with hn
  set d : Per.Bcris l := ((hνu.unit⁻¹ : (Per.Bcris l)ˣ) : Per.Bcris l) ^ n with hd
  have hdn : d * Per.aB l (muOf δ) ^ n = 1 := by
    rw [hd, ← mul_pow, IsUnit.val_inv_mul, one_pow]
  have hm : ((1 : O) ⊗ₜ[ℤ_[l]] (muOf ε ^ H * (muOf δ ^ η * muOf δ ^ (H + η))) : OA l O) =
      (1 ⊗ₜ (muOf ε ^ H)) * ((1 ⊗ₜ (muOf δ ^ η)) * (1 ⊗ₜ (muOf δ ^ (H + η)))) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  refine ⟨((1 : O) ⊗ₜ[ℤ_[l]] d : OB l O) • TWincl (toB l O) T z,
    ⟨(1 : O) ⊗ₜ[ℤ_[l]] (muOf ε ^ H * (muOf δ ^ η * muOf δ ^ (H + η))), cc, ?_, ?_, ?_⟩, ?_⟩
  · have hu : IsUnit (Per.aB l (muOf ε ^ H * (muOf δ ^ η * muOf δ ^ (H + η)))) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow]
      exact (hμu.pow H).mul ((hνu.pow _).mul (hνu.pow _))
    have := hu.map (Algebra.TensorProduct.includeRight : Per.Bcris l →ₐ[ℤ_[l]] OB l O)
    rw [Algebra.TensorProduct.includeRight_apply] at this
    rw [toB_tmul_pt]
    exact this
  · rw [hcc, hm, map_mul, map_mul, mul_smul, mul_smul]
  · rw [hB, smul_smul]
    congr 1
    rw [toB_tmul_pt, toB_tmul_pt, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1
    have hdn' : d * Per.aB l (muOf δ) ^ (η + (H + η)) = 1 := hdn
    rw [map_mul, map_mul, map_pow, map_pow, map_pow]
    linear_combination (Per.aB l (muOf ε) ^ H) * hdn'
  · intro g _ C
    refine sub_mem ?_ (smul_TWincl_mem C T (ι_mem_filZero_of_mul C hdn (isUnit_aDp_of_theta hθν)) z)
    change TWact (galOB O (sQ l g)) T g (((1 : O) ⊗ₜ[ℤ_[l]] d : OB l O) • TWincl (toB l O) T z) ∈ _
    rw [TWact_smul, TWact_TWincl]
    have hg : Per.σB (sQ l g) d * Per.aB l (Per.σA (sQ l g) (muOf δ)) ^ n = 1 := by
      rw [← (GlobalTheory.MemLoc.ActLaws.act_laws l).2.2.2.2.2.1, ← map_pow, ← map_mul, hdn, map_one]
    exact smul_TWincl_mem C T (ι_mem_filZero_of_mul C hg
      (isUnit_aDp_of_theta (theta_σA_ne_zero (sQ l g) hθν))) _
end GlobalTheory.BKGal
