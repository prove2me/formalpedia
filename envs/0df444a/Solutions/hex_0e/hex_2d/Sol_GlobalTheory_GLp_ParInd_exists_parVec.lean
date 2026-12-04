-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.exists_parVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:09.749085+00:00
-- url     : https://prove2.me/submissions/c15edec3-eaed-4878-954f-5a76da1c1036

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Theorems.hex_16.hex_7a.Thm_GlobalTheory_GLp_ParInd_exists_blocks
import Theorems.hex_3e.hex_9f.Thm_GlobalTheory_GLp_ParInd_dg_par
import Theorems.hex_44.hex_34.Thm_GlobalTheory_GLp_ParInd_dg_tl
import Theorems.hex_95.hex_51.Thm_GlobalTheory_GLp_ParInd_dg_br
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_GLp_ParInd_dg_one
import Theorems.hex_0f.hex_76.Thm_GlobalTheory_GLp_ParInd_map_fix
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_GLp_ParInd_eqv_fin
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_GLp_ParInd_blk_val
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_GLp_ParInd_InQ_ent
import Theorems.hex_26.hex_69.Thm_GlobalTheory_GLp_ParInd_InQ_mul
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_ae.hex_fb.Thm_GlobalTheory_GLp_ParInd_lift_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_GLp_finite_group_acts_on_fixK1
import Theorems.hex_42.hex_22.Thm_GlobalTheory_GLq_HcClass_dg_one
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable {π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
  {ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ} {Λ : V →ₗ[ℂ] W} {χ : (ZMod g)ˣ →* ℂˣ}
namespace GlobalTheory.GLp.ParInd
theorem _root_.solution (hΛ : Eqv π σ ν₁ ν₂ Λ)
    (h1 : ∀ u : ℤ_[g]ˣ, ν₁ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) = 1)
    (h2 : ∀ u : ℤ_[g]ˣ, ν₂ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) =
      χ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u))
    (w : V) (hw : w ∈ fixK1 π) (hw0 : Λ w ≠ 0) : ∃ v, IsParVec π a b χ v ∧ Λ v ≠ 0 := by
  have hb := (GlobalTheory.GLp.finite_group_acts_on_fixK1 g _ V π).2 w hw
  let φ : Gn g (a + b) →* ℂ := (Units.coeHom ℂ).comp (χ.comp Matrix.GeneralLinearGroup.det)
  have hφ : ∀ p, φ p = ((χ (Matrix.GeneralLinearGroup.det p) : ℂˣ) : ℂ) := fun p => rfl
  have hφ0 : ∀ p, φ p ≠ 0 := fun p => by rw [hφ]; exact Units.ne_zero _
  let v : V := ∑ p : {p : Gn g (a + b) // InQ a p}, (φ p.1)⁻¹ • π (lift g _ p.1) w
  have hq : ∀ q : Gn g (a + b), InQ a q → π (lift g _ q) v = φ q • v := by
    intro q hq
    let m : {p : Gn g (a + b) // InQ a p} → {p : Gn g (a + b) // InQ a p} := fun p => ⟨q * p.1, hq.mul p.2⟩
    have hm : Function.Bijective m := Finite.injective_iff_bijective.1 fun p p' h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    have e : v = ∑ p : {p : Gn g (a + b) // InQ a p}, (φ (m p).1)⁻¹ • π (lift g _ (m p).1) w :=
      (hm.sum_comp (fun p => (φ p.1)⁻¹ • π (lift g _ p.1) w)).symm
    conv_rhs => rw [e]
    simp only [v, map_sum, map_smul, Finset.smul_sum, m, smul_smul, map_mul, hb.2.2.1]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have := hφ0 q
    have := hφ0 p.1
    field_simp
  refine ⟨v, ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hb.1 _), fun u hu ht hr => ?_, fun y => ?_⟩, ?_⟩
  · rw [hq u ⟨hu, ht⟩, hφ, InQ.det ⟨hu, ht⟩ 1 (fun i j => by rw [Units.val_one, ← hr]; rfl)]
    simp
  · have hy : InQ a (blk a b (a + b) 1 y) := by
      refine ⟨fun i j hj hi => by rw [blk_val]; exact dg_par _ _ i j hj hi, ?_⟩
      ext i j
      rw [blk_val]
      exact dg_tl _ _ i j
    rw [hq _ hy, hφ, hy.det y (fun i j => by rw [blk_val, dg_br])]
  · have e : ∀ p : {p : Gn g (a + b) // InQ a p}, Λ ((φ p.1)⁻¹ • π (lift g _ p.1) w) = Λ w := by
      intro p
      obtain ⟨x, y, -, hy⟩ := exists_blocks p.1 p.2.1
      rw [map_smul, eqv_fin hΛ h1 h2 p.1 1 y p.2.1 (fun i j => (p.2.ent i j).symm) hy w hw,
        lift_one σ _ (map_fix hΛ h1 h2 w hw), smul_smul, ← p.2.det y hy, ← hφ, inv_mul_cancel₀ (hφ0 _), one_smul]
    have hne : Nonempty {p : Gn g (a + b) // InQ a p} := by
      refine ⟨⟨1, fun i j hj hi => ?_, ?_⟩⟩
      · rw [Units.val_one, ← dg_one]; exact dg_par _ _ i j hj hi
      · ext i j
        rw [Units.val_one, ← dg_one]; exact dg_tl _ _ i j
    simp only [v, map_sum, e, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    refine smul_ne_zero ?_ hw0
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 Finset.univ_nonempty).ne'
end GlobalTheory.GLp.ParInd
