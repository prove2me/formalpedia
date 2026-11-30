-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.multiplicity_assembly_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:32:13.913466+00:00
-- url     : https://prove2.me/submissions/59b6d021-583d-42d9-97a9-2ab159082dec

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Theorems.hex_7f.hex_a7.Thm_PositivityTheory_RgBcC_RealD_lr_strictAnti
import Theorems.hex_d0.hex_d7.Thm_PositivityTheory_RgBcC_RealD_Intw_add
import Theorems.hex_7c.hex_41.Thm_PositivityTheory_RgBcC_RealD_Intw_sub
import Theorems.hex_de.hex_df.Thm_PositivityTheory_RgBcC_RealD_Intw_mul
import Theorems.hex_c2.hex_93.Thm_PositivityTheory_RgBcC_RealD_Intw_zero
import Theorems.hex_24.hex_36.Thm_PositivityTheory_RgBcC_RealD_Intw_listMap
import Theorems.hex_2a.hex_83.Thm_PositivityTheory_RgBcC_RealD_Intw_lift
import Theorems.hex_e1.hex_6e.Thm_PositivityTheory_RgBcC_RealD_Intw_capS
import Theorems.hex_fb.hex_85.Thm_PositivityTheory_RgBcC_RealD_Intw_algHom
import Theorems.hex_db.hex_87.Thm_PositivityTheory_RgBcC_RealD_Intw_eq
import Theorems.hex_03.hex_09.Thm_PositivityTheory_RgBcC_RealD_qOp_intw
import Theorems.hex_1b.hex_3b.Thm_PositivityTheory_RgBcC_RealD_first_add_second_levi_family
import Theorems.hex_3f.hex_ff.Thm_PositivityTheory_RgBcC_RealD_first_sub_second_levi_family
import Theorems.hex_d2.hex_3f.Thm_PositivityTheory_RgBcC_RealD_fc_stab
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution : MultiplicityAssembly := by
  intro hP hI hH hA hLS hLR hSC hCC h4 h5
  intro n lam hlam lev hlev V _ _ E1 E2 hadm v w hv hw hv0 hx
  have hp : IsPairA E1 E2 := ⟨hadm.gl1, hadm.gl2, hadm.comm⟩
  obtain ⟨a, ha, hav⟩ := hP n lam lev V E1 E2 hadm _ v w hv hw hv0 hx
  obtain ⟨b, hb, hcong⟩ := hH n lev hlev.1 a ha
  obtain ⟨σ1, σ2, hsh, hcap⟩ := hCC n lam hlam lev hlev
  let B : Submodule ℂ (Cq n V) := bdSub lev E1 E2
  let FrobeniusMapsXPow : Fin n → Fin n → Module.End ℂ (Cq n V ⧸ B) := fun p q => qOp B (firstLeviFamily lev E1 E2 p q)
  let FiniteCocycleOfIntegral : Fin n → Fin n → Module.End ℂ (Cq n V ⧸ B) := fun p q => qOp B (secondLeviFamily lev E1 E2 p q)
  have i1 : ∀ p q, Intw B.mkQ (firstLeviFamily lev E1 E2 p q) (FrobeniusMapsXPow p q) := fun p q =>
    qOp_intw B _ (fc_stab hLS hlev.1 hp p q).1
  have i2 : ∀ p q, Intw B.mkQ (secondLeviFamily lev E1 E2 p q) (FiniteCocycleOfIntegral p q) := fun p q =>
    qOp_intw B _ (fc_stab hLS hlev.1 hp p q).2
  have hsurj : Function.Surjective B.mkQ := B.mkQ_surjective
  have hLq : IsLevPairA lev FrobeniusMapsXPow FiniteCocycleOfIntegral := by
    intro p q r s h1 h2
    obtain ⟨r1, r2, r3⟩ := hLR n lev hlev.1 V E1 E2 hp p q r s h1 h2
    have ite1 : ∀ (c : Prop) [Decidable c] (x y : Fin n),
        Intw B.mkQ (if c then firstLeviFamily lev E1 E2 x y else 0) (if c then FrobeniusMapsXPow x y else 0) := fun c _ x y => by
      split_ifs
      · exact i1 x y
      · exact Intw.zero
    have ite2 : ∀ (c : Prop) [Decidable c] (x y : Fin n),
        Intw B.mkQ (if c then secondLeviFamily lev E1 E2 x y else 0) (if c then FiniteCocycleOfIntegral x y else 0) := fun c _ x y => by
      split_ifs
      · exact i2 x y
      · exact Intw.zero
    exact ⟨Intw.eq (((i1 p q).mul (i1 r s)).sub ((i1 r s).mul (i1 p q))) ((ite1 _ p s).sub (ite1 _ r q)) hsurj r1,
      Intw.eq (((i2 p q).mul (i2 r s)).sub ((i2 r s).mul (i2 p q))) ((ite2 _ p s).sub (ite2 _ r q)) hsurj r2,
      Intw.eq ((i1 p q).mul (i2 r s)) ((i2 r s).mul (i1 p q)) hsurj r3⟩
  let ν : Fin n → ℝ := fun a => muQ lam lev a + 2 * rhoU lev a
  have hcent : ∀ a c, lev a = lev c → ν a = ν c := by
    intro a c h
    simp only [ν, muQ, rhoU, h, hlev.2 a c h]
  let c : Cq n V ⧸ B := B.mkQ (Pi.single (omU lev) v : Cq n V)
  have hsemi : ∀ a' c', lev a' = lev c' → (FrobeniusMapsXPow a' c' + FiniteCocycleOfIntegral a' c') c = if a' = c' then (ν a' : ℂ) • c else 0 := by
    intro a' c' h
    rw [((i1 a' c').add (i2 a' c')) _, hSC n lam hlam lev hlev V E1 E2 hadm v hv a' c' h]
    split_ifs <;> simp [c, ν]
  have hcap1 : ∀ u : ℂ, capProd FrobeniusMapsXPow lev σ1 u c = (∏ a, (u + (Lr lam a : ℂ))) • c := by
    intro u
    have hi := Intw.listMap (π := B.mkQ) (levs lev) (fun j => Intw.capS i1 lev j (u - σ1 j))
    simp only [capProd, c]
    rw [hi, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hcap V E1 E2 hadm v hv u).1
  have hcap2 : ∀ u : ℂ, capProd FiniteCocycleOfIntegral lev σ2 u c = (∏ a, (u + (Lr lam a : ℂ))) • c := by
    intro u
    have hi := Intw.listMap (π := B.mkQ) (levs lev) (fun j => Intw.capS i2 lev j (u - σ2 j))
    simp only [capProd, c]
    rw [hi, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hcap V E1 E2 hadm v hv u).2
  have hS5 := h5 n (Lr lam) (lr_strictAnti hlam) lev hlev.1 ν σ1 σ2 hsh (Cq n V ⧸ B) FrobeniusMapsXPow FiniteCocycleOfIntegral hLq c hsemi hcap1 hcap2
  obtain ⟨z, hz⟩ := h4 n lev hlev.1 b hb ν hcent
  let sc : ℕ × ℂ → ℂ := fun p => ∏ a ∈ blk lev p.1, (p.2 + σ1 p.1 + (Lr lam a : ℂ))
  have hev : ∀ z : FreeAlgebra ℂ (ℕ × ℂ), evCap lev FrobeniusMapsXPow z c = FreeAlgebra.lift ℂ sc z • c := by
    intro z
    induction z using FreeAlgebra.induction with
    | grade0 r => simp [Module.algebraMap_end_apply]
    | grade1 p => simp [evCap, sc, hS5 p.1 p.2]
    | mul x y hx hy => rw [map_mul, map_mul, Module.End.mul_apply, hy, map_smul, hx, smul_smul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul]
  have hkill : ∀ l : Lt n, l.1 = false → inUU lev l → xL E1 E2 l v = 0 := by
    intro l hl _
    have hlt : l.2.1.1 < l.2.1.2 := l.2.2
    simp only [xL, hl, Bool.false_eq_true, if_false]
    exact hv.2 _ _ hlt rfl
  obtain ⟨y, hyS, hyD, hyEq⟩ := hA n lev hlev.1 a b ha hcong V E1 E2 hp v hkill
  have iL : Intw B.mkQ (evLc lev E1 E2 b) (evLv lev FrobeniusMapsXPow FiniteCocycleOfIntegral b) := by
    refine Intw.algHom _ _ (fun p => ?_) b
    obtain ⟨s, p1, p2⟩ := p
    by_cases h : lev p1 = lev p2
    · cases s
      · have e : evLv lev FrobeniusMapsXPow FiniteCocycleOfIntegral (FreeAlgebra.ι ℂ (false, p1, p2)) = FrobeniusMapsXPow p1 p2 + FiniteCocycleOfIntegral p1 p2 := by
          simp [evLv, h, kA]
        rw [e, ← first_add_second_levi_family]
        exact (i1 p1 p2).add (i2 p1 p2)
      · have e : evLv lev FrobeniusMapsXPow FiniteCocycleOfIntegral (FreeAlgebra.ι ℂ (true, p1, p2)) = FrobeniusMapsXPow p1 p2 - FiniteCocycleOfIntegral p1 p2 := by
          simp [evLv, h, pA]
        rw [e, ← first_sub_second_levi_family]
        exact (i1 p1 p2).sub (i2 p1 p2)
    · have e1 : evLc lev E1 E2 (FreeAlgebra.ι ℂ (s, p1, p2)) = 0 := by simp [evLc, h]
      have e2 : evLv lev FrobeniusMapsXPow FiniteCocycleOfIntegral (FreeAlgebra.ι ℂ (s, p1, p2)) = 0 := by simp [evLv, h]
      rw [e1, e2]
      exact Intw.zero
  have hbd : bdL (inUU lev) E1 E2 y ∈ B := Submodule.mem_map.2 ⟨y, ⟨hyS, hyD⟩, rfl⟩
  have hcw : B.mkQ (Pi.single (omU lev) w : Cq n V) = FreeAlgebra.lift ℂ sc z • c := by
    have e1 : B.mkQ (Pi.single (omU lev) (evKP E1 E2 a v) - evLc lev E1 E2 b (Pi.single (omU lev) v) : Cq n V) = 0 := by
      rw [hyEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hbd
    rw [map_sub, sub_eq_zero, ← iL] at e1
    rw [← hav, e1, hz (Cq n V ⧸ B) FrobeniusMapsXPow FiniteCocycleOfIntegral hLq c hsemi, hev z]
  refine ⟨FreeAlgebra.lift ℂ sc z, ?_⟩
  have hmem : w - FreeAlgebra.lift ℂ sc z • v ∈ hwSp E1 E2 (muQ lam lev) := sub_mem hw (Submodule.smul_mem _ _ hv)
  have hzero : (Pi.single (omU lev) (w - FreeAlgebra.lift ℂ sc z • v) : Cq n V) ∈ B := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, Pi.single_sub, Pi.single_smul, map_sub, map_smul, hcw]
    simp [c]
  obtain ⟨y', ⟨hy'S, hy'D⟩, hy'⟩ := Submodule.mem_map.1 hzero
  exact sub_eq_zero.1 (hI n lam hlam lev hlev V E1 E2 hadm _ y' hmem hy'S hy'D hy')
end PositivityTheory.RgBcC.RealD
