-- Prove2me | solution 1 for GlobalTheory.RedFun.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:47:56.852517+00:00
-- url     : https://prove2.me/submissions/2329a13d-5219-446b-b3a7-85f05aad780c

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_EtaleExact_ioE_injective
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_RedFun_redT_tmul
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_TorsionBoundCompare_unit_cancel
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.RedFun.redT_tmul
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
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
variable {E ρ}
namespace GlobalTheory.RedFun
theorem _root_.solution (hO : Function.Injective (algebraMap O LL)) :
    ∃ (e : ↥(DΔ W W.one)) (e₀ : ↥W.one.L.T), Submodule.span O {e₀} = ⊤ ∧ e₀ ≠ 0 ∧
      E.jD W.one e = (1 : RW) ⊗ₜ[O] e₀ ∧ W.N W.one = Submodule.span (LetA O n) {(e : W.DD W.one)} ∧
      ∀ c c' : LetA O n, c • (e : W.DD W.one) = c' • (e : W.DD W.one) → c = c' := by
  obtain ⟨e, e₀, h1, h2, h3⟩ := E.one_e
  obtain ⟨e', e₀', -, h4⟩ := GlobalTheory.TorsionBoundCompare.unit_cancel E hO
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 (show e₀' ∈ Submodule.span O {e₀} by rw [h1]; trivial)
  refine ⟨⟨e, fun δ _ => ?_⟩, e₀, h1, ?_, h2, h3, fun c c' hc => ?_⟩
  · obtain ⟨g, rfl⟩ := W.resΓ_onto δ
    have h5 : W.one.actT g e₀ = e₀ := Subtype.ext (W.one_triv g _)
    apply E.jD_inj
    rw [E.jD_act, h2]
    simp [TWact, h5]
  · rintro rfl
    obtain ⟨x, hx, hT⟩ := W.one_line
    have hm : (⟨x, by rw [hT]; exact Submodule.mem_span_singleton_self x⟩ : ↥W.one.L.T) ∈
        Submodule.span O {(0 : ↥W.one.L.T)} := by rw [h1]; trivial
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hm
    exact hx (congrArg Subtype.val hm)
  · apply W.EE_inj
    apply EtaleExact.ioE_injective E
    apply h4
    have h6 := congrArg (E.jD W.one) hc
    change E.jD W.one (c • e) = E.jD W.one (c' • e) at h6
    rw [← algebraMap_smul W.EE c, ← algebraMap_smul W.EE c', E.jD_smul, E.jD_smul, h2] at h6
    rw [← ho, tmul_smul, smul_comm _ o, smul_comm _ o, h6]
end GlobalTheory.RedFun
