-- Prove2me | solution 1 for GlobalTheory.LocGL.ProjLine.ballFn_mem_funs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:37:32.491661+00:00
-- url     : https://prove2.me/submissions/e5ba110e-6c17-4101-a669-4c77417400c6

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_84.hex_26.Thm_GlobalTheory_LocGL_ProjLine_exists_radii
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_LocGL_ProjLine_stable_funs
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_5a.hex_2a.Thm_GlobalTheory_LocGL_ProjLine_Stable_ballFn_mem_and_one_mem_of_sub_mem
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_LocGL_ProjLine_ballFn_sub_mem_of_radial
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c2.hex_1b.Thm_GlobalTheory_SmGL_IwahoriOnto_exists_fixed_map_eq
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_SmGL_isSmooth_smoothRep
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [DecidableEq k]
namespace GlobalTheory.LocGL.ProjLine
theorem _root_.solution {S : Subrepresentation (smoothRep (funRep k))} {F : OnePoint k → ℂ} (hF : F ∈ funs S) {a : k}
    (ha : F a ≠ F ∞) : ballFn (0 : k) 1 ∈ funs S ∧ (fun _ => (1 : ℂ)) ∈ funs S := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer k
  obtain ⟨F₁, h1, e1⟩ := (stable_funs S).1 F hF 1 a one_ne_zero
    (fun x => x.elim (F ∞) fun y => F ((1 * y + a : k) : OnePoint k)) rfl fun _ => rfl
  let H : Subgroup (GL (Fin 2) k) := KO k (Fin 2) ⊓ MulAction.stabilizer _ (∞ : OnePoint k) ⊓
    MulAction.stabilizer _ ((0 : k) : OnePoint k)
  have hH : ∀ g, g ∈ H ↔ g ∈ KO k (Fin 2) ∧ g.val 1 0 = 0 ∧ g.val 0 1 = 0 := fun g => by
    simp only [H, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, OnePoint.smul_infty_eq_self_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    have h2 : g.val 1 1 ≠ 0 := fun e => g.det_ne_zero (by simp [det_fin_two, h, e])
    simp [OnePoint.smul_some_eq_ite, h2]
  have hc : IsCompact (H : Set (GL (Fin 2) k)) := by
    have := (SplitWeil.Model.secondCountable_and_t2_local_field (k := k)).2
    convert (SplitFlip.isCompact_KO (k := k) (n := Fin 2)).inter_right
      ((isClosed_eq (Units.continuous_val.matrix_elem 1 0) (continuous_const (y := (0 : k)))).inter
        (isClosed_eq (Units.continuous_val.matrix_elem 0 1) (continuous_const (y := (0 : k))))) using 1
    exact Set.ext hH
  have hs : IsSmooth S.toRepresentation := (IsSubquotient.of_injective (σ := S.toRepresentation)
    ⟨S.toSubmodule.subtype, fun _ => rfl⟩ Subtype.val_injective).isSmooth (isSmooth_smoothRep _)
  let ev : OnePoint k → S.toSubmodule →ₗ[ℂ] ℂ := fun x =>
    LinearMap.proj x ∘ₗ (smoothPart (funRep k)).subtype ∘ₗ S.toSubmodule.subtype
  obtain ⟨v, hv, e⟩ := IwahoriOnto.exists_fixed_map_eq hs hc (ev (0 : k) - ev ∞) ⟨F₁, h1⟩ fun g hg => by
    show F₁.1 (g⁻¹ • _) - F₁.1 (g⁻¹ • _) = F₁.1 _ - F₁.1 _
    rw [(inv_mem hg).1.2, (inv_mem hg).2]
  have e2 : v.1.1 (0 : k) - v.1.1 ∞ = F a - F ∞ := e.trans (by
    show F₁.1 _ - F₁.1 _ = _
    rw [show F₁.1 = _ from e1]
    simp)
  obtain ⟨⟨r, hr, h2⟩, h3⟩ := exists_radii v.1.2
  refine Stable.ballFn_mem_and_one_mem_of_sub_mem k _ (stable_funs S) ϖ hϖ (ballFn_sub_mem_of_radial k _ (stable_funs S) v.1.1 ⟨v.1, v.2, rfl⟩
    (fun u x hu => ?_) ⟨r, hr, fun x hx => by simpa using h2 0 x hx⟩ h3
    (fun h => ha (by rw [← sub_eq_zero, ← e2, h, sub_self])) ϖ hϖ)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let t : Fin 2 → kˣ := ![Units.mk0 u hu0, 1]
  have ht : diagT k (Fin 2) t ∈ H := (hH _).2 ⟨iwahori_le_KO k _ (diagT_mem_iwahori fun i => by
    fin_cases i <;> simp [t, hu]), by simp [val_diagT], by simp [val_diagT]⟩
  have h4 := congrArg (fun y => y.1.1 x) (IndDual.mem_fixed_iff.1 hv _ (inv_mem ht))
  refine Eq.trans (congrArg v.1.1 ?_) h4
  simp [OnePoint.smul_some_eq_ite, val_diagT, t]
end GlobalTheory.LocGL.ProjLine
