-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.main_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:45.231701+00:00
-- url     : https://prove2.me/submissions/81ad9f74-2637-475e-bf01-79e496633efb

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_66.hex_74.Thm_GlobalTheory_WeightOrderLemmas_cof_mem
import Theorems.hex_18.hex_20.Thm_GlobalTheory_WeightOrderLemmas_cof_act
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_WeightOrderLemmas_cof_inj
import Theorems.hex_65.hex_4d.Thm_GlobalTheory_WeightOrderLemmas_cof_surj
import Theorems.hex_7e.hex_5b.Thm_GlobalTheory_WeightOrderLemmas_rowAct_dd
import Theorems.hex_a8.hex_6f.Thm_GlobalTheory_WeightOrderLemmas_emb_dd
import Theorems.hex_85.hex_01.Thm_GlobalTheory_WeightOrderLemmas_tensor_iff
import Theorems.hex_d7.hex_cc.Thm_GlobalTheory_WeightOrderLemmas_fw_surj
import Theorems.hex_0c.hex_5e.Thm_GlobalTheory_WeightOrderLemmas_cof_fw
import Theorems.hex_0a.hex_7f.Thm_GlobalTheory_WeightOrderLemmas_letAct_fw
import Theorems.hex_98.hex_54.Thm_GlobalTheory_WeightOrderLemmas_inv_fw
import Theorems.hex_9e.hex_9e.Thm_GlobalTheory_WeightOrderLemmas_deg_fw
import Theorems.hex_bb.hex_55.Thm_GlobalTheory_WeightOrderLemmas_harm_fw
import Theorems.hex_65.hex_1b.Thm_GlobalTheory_WeightOrderLemmas_degC_eq
import Theorems.hex_2a.hex_aa.Thm_GlobalTheory_WeightOrderLemmas_exp_nonneg
import Theorems.hex_01.hex_19.Thm_GlobalTheory_WeightOrderLemmas_natW_add
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_WeightOrderLemmas_natW_anti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (φ : K →+* ℂ) (h : Dw.p + Dw.q ≤ n) (a : (E →+* ℂ) × ℕ → ℕ) (s : Ix → ℤ) (lam : Ix → DomWeight n)
    (ha : ∀ τ : E →+* ℂ, Antitone fun i : ℕ => a (τ, i)) (hw : WtIs Dw pl a s lam) :
    (∀ P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i),
      ∃ F ∈ VV K lam, cof Dw pl K n P = detFac Dw pl K a s lam * F) ∧
    (∀ F ∈ VV K lam, ∃! P : MvPolynomial (Letter (E →+* ℂ) Dw.mult n) K,
      (P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i)) ∧
        cof Dw pl K n P = detFac Dw pl K a s lam * F) ∧
    ∀ g : Ix → GL (Fin n) K, ∀ P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i),
      ∀ F ∈ VV K lam, cof Dw pl K n P = detFac Dw pl K a s lam * F →
        cof Dw pl K n (letAct Dw pl K g P) =
          (∏ t : Ix, Matrix.det (Units.val (g t)) ^ (-s t)) • (detFac Dw pl K a s lam * actP lam g F) := by
  haveI : CharZero K := φ.charZero
  have hsurj : Function.Surjective (rename (R := K) (fw (n := n) Dw he)) := rename_surjective _ (fw_surj Dw he)
  have hmem : ∀ P : MvPolynomial (Lt Ix Dw.p Dw.q n) K,
      (rename (fw Dw he) P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i)) ↔
        (∀ i, lp xl yl i P = 0) ∧ Inv P ∧ Deg Prod.fst (aa Dw pl a) P := by
    intro P
    rw [← harm_fw Dw he, ← inv_fw Dw he, ← deg_fw Dw he]
    rfl
  have hT := tensor_iff (K := K) (fun t => natW_anti (lam t)) (natW_add Dw he h hw)
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨P, rfl⟩ := hsurj P
    obtain ⟨-, h2, h3⟩ := (hmem P).1 hP
    rw [cof_fw Dw he h]
    exact (hT _).1 (cof_mem h h3 h2)
  · intro F hF
    obtain ⟨Q, h1, h2, h3, h4⟩ := cof_surj h φ (aa Dw pl a) (fun t i j hij => ha _ hij) (fun t i j hij => ha _ hij)
      (fun t i j hij => by
        rw [← natW_add Dw he h hw, ← natW_add Dw he h hw]
        exact Nat.add_le_add_right (natW_anti _ hij) _) ((hT _).2 ⟨F, hF, rfl⟩)
    refine ⟨rename (fw Dw he) Q, ⟨(hmem Q).2 ⟨h3, h2, h1⟩, by rw [cof_fw Dw he h, h4]; rfl⟩, ?_⟩
    rintro P ⟨hP, hP'⟩
    obtain ⟨P, rfl⟩ := hsurj P
    obtain ⟨k1, -, k3⟩ := (hmem P).1 hP
    rw [cof_fw Dw he h] at hP'
    congr 1
    rw [← sub_eq_zero]
    refine cof_inj h φ ((weightedHomogeneousSubmodule K _ _).sub_mem k3 h1) (fun i => ?_) ?_
    · have e1 := k1 i
      have e2 := h3 i
      simp only [lp, map_sub, Finset.sum_sub_distrib] at e1 e2 ⊢
      rw [e1, e2, sub_zero]
    · rw [map_sub, hP', h4]
      exact sub_self _
  · intro g P hP F _ hF
    obtain ⟨P, rfl⟩ := hsurj P
    obtain ⟨-, -, h3⟩ := (hmem P).1 hP
    rw [cof_fw Dw he h] at hF
    rw [letAct_fw, cof_fw Dw he h, cof_act h g h3, hF, map_mul]
    have e1 : trAct g (detFac Dw pl K a s lam) =
        (∏ t, (g t : Matrix (Fin n) (Fin n) K).det ^ ((degC Dw pl a t : ℤ) + (lam t).detShift - s t).toNat) •
          detFac Dw pl K a s lam := by
      simp only [detFac, ← emb_dd, map_prod, map_pow, trAct, (blockActTensor K K Ix n n _).1, rowAct_dd, map_mul,
        Matrix.det_transpose, smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib, algHom_C, algebraMap_eq]
    rw [e1, actP, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    rw [detTwK, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [detPow, Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply, ← degC_eq Dw he]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have h0 : (g t : Matrix (Fin n) (Fin n) K).det ≠ 0 := (g t).det_ne_zero
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ h0, ← zpow_add₀ h0,
        Int.toNat_of_nonneg (exp_nonneg Dw he h hw hn t)]
      congr 1
      ring
end GlobalTheory.WeightOrderLemmas
