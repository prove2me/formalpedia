-- Prove2me | solution 1 for PositivityTheory.RgHe3.casimir_bound_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:31.497425+00:00
-- url     : https://prove2.me/submissions/fad0cb58-2482-4d08-ac91-30b37388b78d

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_c1.hex_7a.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_comm_casimir
import Theorems.hex_36.hex_19.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_comm_casimirK
import Theorems.hex_02.hex_a9.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_uOp_apply
import Theorems.hex_e3.hex_df.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_apply_real
import Theorems.hex_37.hex_22.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_real_smul
import Theorems.hex_e9.hex_18.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_self
import Theorems.hex_95.hex_36.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_le
import Theorems.hex_77.hex_7f.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_comm
import Theorems.hex_0a.hex_8b.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_uOp_symm
import Theorems.hex_0f.hex_20.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_uOp
import Theorems.hex_48.hex_c2.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_symm
import Theorems.hex_16.hex_78.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_re
import Theorems.hex_e5.hex_aa.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_norm_le_bOp
import Theorems.hex_72.hex_3d.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_comm_bOp
import Theorems.hex_e0.hex_53.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_det_unit
import Theorems.hex_1c.hex_fc.Thm_P2M_PositivityTheory_RgHe3_CasimirBoundOperators_inv_mem__9ef97f3fc69a
import Theorems.hex_01.hex_88.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_adj_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3b.hex_30.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_actM_single__1981af085db5
import Theorems.hex_4e.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_comm
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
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
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open CasimirBoundOperators
set_option maxHeartbeats 1000000
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → Markov → PosNeg → Inv → Commutant → AdEq → CasAd → Cut := by
  intro hSq hMk hPN hInv hCom hAd hCA n ε H _ _ _ ρ hρ hDense ν κ S y hS hy hq
  have hD := isDerivedOn_smE hρ
  have hE : IsGlRep (smE ε ρ) := hD.glRep
  have hU : IsInfUnitary ε (smE ε ρ) := isInfUnitary_of_isDerivedOn hρ hD
  have hSq' := hSq n ε (smD ε ρ) (smE ε ρ) hE hU
  have hR : 0 < 2 * S := by linarith
  have hΩs : ∀ x y : smD ε ρ, ⟪casimir (smE ε ρ) x, y⟫_ℂ = ⟪x, casimir (smE ε ρ) y⟫_ℂ := fun x y => (hSq' x).2.2 y
  have hΩE : ∀ a b x, casimir (smE ε ρ) (smE ε ρ a b x) = smE ε ρ a b (casimir (smE ε ρ) x) := fun a b x => by
    have h := congrArg (fun F : Module.End ℂ (smD ε ρ) => F x) (casimir_comm hE a b)
    simpa only [Module.End.mul_apply] using h
  have hΩK : ∀ x, casimir (smE ε ρ) (casimirK ε (smE ε ρ) x) = casimirK ε (smE ε ρ) (casimir (smE ε ρ) x) :=
    comm_casimirK ε (smE ε ρ) _ hΩE
  have hBs := bOp_symm hΩs κ (2 * S)
  have hBn := norm_le_bOp hΩs κ (2 * S)
  have hadj : ∀ i : {g : Matrix (Fin n) (Fin n) ℂ // g ∈ UJset ε}, ∃ j : {g : Matrix (Fin n) (Fin n) ℂ // g ∈ UJset ε},
      ContinuousLinearMap.adjoint (ρ i.1) = ρ j.1 := fun i => ⟨⟨i.1⁻¹, inv_mem' i.2⟩, adj_eq hρ i.2⟩
  have hUp : ∀ i : {g : Matrix (Fin n) (Fin n) ℂ // g ∈ UJset ε}, ∀ x : smD ε ρ, ∃ y : smD ε ρ,
      (y : H) = ρ i.1 x ∧ (bOp (casimir (smE ε ρ)) κ (2 * S) y : H) = ρ i.1 (bOp (casimir (smE ε ρ)) κ (2 * S) x) := by
    intro i x
    obtain ⟨T', hT'1, hT'2⟩ := hAd n ε H ρ hρ i.1 i.2
    have hcas := hCA n (smD ε ρ) (smE ε ρ) i.1 (det_unit i.2)
    have key : ∀ x, T' (casimir (smE ε ρ) x) = casimir (smE ε ρ) (T' x) := fun x => by
      calc T' (casimir (smE ε ρ) x) = ∑ a, ∑ b, T' (actM (smE ε ρ) (Matrix.single a b 1)
              (actM (smE ε ρ) (Matrix.single b a 1) x)) := by
            simp only [casimir, LinearMap.sum_apply, Module.End.mul_apply, map_sum, actM_single']
        _ = ∑ a, ∑ b, actM (smE ε ρ) (i.1 * Matrix.single a b 1 * i.1⁻¹)
              (actM (smE ε ρ) (i.1 * Matrix.single b a 1 * i.1⁻¹) (T' x)) := by
            simp only [hT'2]
        _ = casimir (smE ε ρ) (T' x) := by
            rw [← hcas]; simp only [LinearMap.sum_apply, Module.End.mul_apply]
    refine ⟨T' x, hT'1 x, ?_⟩
    rw [← comm_bOp key, hT'1]
  have hCm : ∀ T : H →L[ℂ] H, (∀ i : {g : Matrix (Fin n) (Fin n) ℂ // g ∈ UJset ε}, Commute T (ρ i.1)) →
      ∀ x : smD ε ρ, ∃ y : smD ε ρ, (y : H) = T x ∧
        (bOp (casimir (smE ε ρ)) κ (2 * S) y : H) = T (bOp (casimir (smE ε ρ)) κ (2 * S) x) := by
    intro T hT x
    obtain ⟨T', hT'1, hT'2⟩ := hCom n ε H ρ hρ T fun g hg => hT ⟨g, hg⟩
    refine ⟨T' x, hT'1 x, ?_⟩
    rw [← comm_bOp (comm_casimir _ T' hT'2), hT'1]
  obtain ⟨T, hTsa, hTc, hTB⟩ := hInv H (smD ε ρ) (bOp (casimir (smE ε ρ)) κ (2 * S))
    {g : Matrix (Fin n) (Fin n) ℂ // g ∈ UJset ε} (fun i => ρ i.1) hDense hBs hBn hadj hUp hCm
  obtain ⟨T1, hT11, hT12⟩ := hCom n ε H ρ hρ T fun g hg => hTc ⟨g, hg⟩
  set a : H →L[ℂ] H := T - (((2⁻¹ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) with ha_def
  have ha_apply : ∀ x, a x = T x - (((2⁻¹ : ℝ)) : ℂ) • x := fun x => by simp [ha_def]
  have ha : IsSelfAdjoint a := by
    refine hTsa.sub ?_
    show star ((((2⁻¹ : ℝ)) : ℂ) • (1 : H →L[ℂ] H)) = (((2⁻¹ : ℝ)) : ℂ) • (1 : H →L[ℂ] H)
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have haC : ∀ g ∈ UJset ε, Commute a (ρ g) := fun g hg =>
    (hTc ⟨g, hg⟩).sub_left ((Commute.one_left _).smul_left _)
  obtain ⟨p, m, hapm, hmp, hp0, hm0, hcomm⟩ := hPN H a ha
  have hapm' : ∀ x, a x = p x - m x := fun x => by rw [hapm]; rfl
  obtain ⟨p1, hp11, hp12⟩ := hCom n ε H ρ hρ p fun g hg => (hcomm _ (haC g hg)).1
  obtain ⟨m1, hm11, hm12⟩ := hCom n ε H ρ hρ m fun g hg => (hcomm _ (haC g hg)).2
  refine ⟨LinearMap.ker m1, fun a b v hv => ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hm12, hv, map_zero]
  ·
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hmw1 : m1 (bOp (casimir (smE ε ρ)) κ (2 * S) x) = 0 := by
      rw [comm_bOp (comm_casimir _ m1 hm12), hx, map_zero]
    have hmw : m ((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H) = 0 := by
      rw [← hm11, hmw1]; rfl
    have hTw := hTB x
    have h1 : 0 ≤ (⟪a ((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H),
        ((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H)⟫_ℂ).re := by
      rw [hapm', hmw, sub_zero]; exact hp0 _
    rw [ha_apply, hTw, inner_sub_left, Complex.sub_re, re_inner_real_smul, re_inner_self] at h1
    have h3 := re_inner_le (x : H) ((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H)
    have h4 := bOp_re hΩs κ (2 * S) x
    have h5 : (⟪(x : H), ((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H)⟫_ℂ).re =
        (⟪bOp (casimir (smE ε ρ)) κ (2 * S) x, x⟫_ℂ).re := re_inner_comm _ _
    have h6 := re_uOp (Ω := casimir (smE ε ρ)) κ x
    have h7 := re_inner_le (uOp (casimir (smE ε ρ)) κ x) x
    set X := ‖x‖ with hX
    set W := ‖((bOp (casimir (smE ε ρ)) κ (2 * S) x : smD ε ρ) : H)‖ with hW
    set V := ‖uOp (casimir (smE ε ρ)) κ x‖ with hV
    have hX0 : 0 ≤ X := norm_nonneg _
    have hW0 : 0 ≤ W := norm_nonneg _
    have hV0 : 0 ≤ V := norm_nonneg _
    have hxX : ‖(x : H)‖ = X := rfl
    rw [hxX] at h3
    have hWX : W ≤ 2 * X := by nlinarith
    have hq2 : (2 * S) ^ 2 * ((2 * S) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hV2 : V ^ 2 ≤ (2 * S) ^ 2 * X ^ 2 := by
      have h8 : ((2 * S) ^ 2)⁻¹ * V ^ 2 ≤ X ^ 2 := by nlinarith
      have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (2 * S))
      rw [← mul_assoc, hq2, one_mul] at h9
      exact h9
    have hVX : V ≤ 2 * S * X := by
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ 2 * S * X := by positivity
      have := mul_lt_mul'' hc hc h0 h0
      nlinarith
    have : (⟪uOp (casimir (smE ε ρ)) κ x, x⟫_ℂ).re ≤ 2 * S * X ^ 2 := by nlinarith
    nlinarith
  ·
    have hx0 : bOp (casimir (smE ε ρ)) κ (2 * S) (T1 y) = y := by
      apply Subtype.ext
      rw [← comm_bOp (comm_casimir _ T1 hT12), hT11, hTB]
    set Z : Submodule ℂ (smD ε ρ) := LinearMap.ker (casimirK ε (smE ε ρ) - (κ : ℂ) • LinearMap.id) with hZ
    have memZ : ∀ z, z ∈ Z ↔ casimirK ε (smE ε ρ) z = (κ : ℂ) • z := fun z => by
      rw [hZ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have hyc := hy.cas
    have hx0Z : T1 y ∈ Z := by
      rw [memZ, ← comm_casimirK ε _ T1 hT12, hyc, map_smul]
    have hZu : ∀ z ∈ Z, uOp (casimir (smE ε ρ)) κ z ∈ Z := fun z hz => by
      rw [memZ] at hz ⊢
      try simp only [uOp_apply]
      rw [map_sub, map_smul, hz, ← hΩK z, hz, map_smul, smul_sub]
    have hZpos : ∀ z ∈ Z, 0 ≤ (⟪uOp (casimir (smE ε ρ)) κ z, z⟫_ℂ).re := fun z hz => by
      rw [memZ] at hz
      rw [re_uOp]
      have h1 := (hSq' z).2.1
      rw [hz, re_inner_real_smul, re_inner_self] at h1
      have h2 : 0 ≤ ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), ‖smE ε ρ a b z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hM := hMk (smD ε ρ) (uOp (casimir (smE ε ρ)) κ) Z (2 * S) (uOp_symm hΩs κ) hR hZu hZpos (T1 y) hx0Z
    rw [← bOp_apply_real, hx0, re_uOp] at hM
    rw [inner_sub_left, Complex.sub_re, re_inner_self] at hM
    have hT1y : (⟪T1 y, y⟫_ℂ).re = (⟪T (y : H), (y : H)⟫_ℂ).re := by
      show (⟪((T1 y : smD ε ρ) : H), (y : H)⟫_ℂ).re = _
      rw [hT11]
    rw [hT1y] at hM
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy.ne
    have hy2 : 0 < ‖y‖ ^ 2 := by positivity
    have hbig : 3 / 4 * ‖y‖ ^ 2 ≤ (⟪T (y : H), (y : H)⟫_ℂ).re := by
      have h1 : (κ * ‖y‖ ^ 2 - (⟪casimir (smE ε ρ) y, y⟫_ℂ).re) / (2 * (2 * S)) ≤ S * ‖y‖ ^ 2 / (2 * (2 * S)) :=
        div_le_div_of_nonneg_right hq (by positivity)
      have h2 : S * ‖y‖ ^ 2 / (2 * (2 * S)) = ‖y‖ ^ 2 / 4 := by field_simp; ring
      linarith
    have hpy : p (y : H) ≠ 0 := by
      intro hpy
      have h1 := hm0 (y : H)
      have h2 : (⟪a (y : H), (y : H)⟫_ℂ).re = -(⟪m (y : H), (y : H)⟫_ℂ).re := by
        rw [hapm', hpy, zero_sub, inner_neg_left, Complex.neg_re]
      rw [ha_apply, inner_sub_left, Complex.sub_re, re_inner_real_smul, re_inner_self] at h2
      have hyH : ‖(y : H)‖ = ‖y‖ := rfl
      rw [hyH] at h2
      linarith
    have hfin := hy.fin
    obtain ⟨F, hFd, hFk, hyF⟩ := hfin
    have := hFd
    have hm : p1 y ∈ LinearMap.ker m1 := by
      rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, hm11, hp11]
      rw [← ContinuousLinearMap.mul_apply, hmp, ContinuousLinearMap.zero_apply]
    have hne : p1 y ≠ 0 := fun h => hpy (by rw [← hp11, Submodule.coe_eq_zero]; exact h)
    have hst : IsKStableSub ε (smE ε ρ) (F.map p1) := by
      intro a b hab v hv
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 hv
      rw [← hwv, ← hp12]
      exact Submodule.mem_map_of_mem (f := p1) (hFk a b hab w hw)
    have hwt : IsWt (smE ε ρ) ν (p1 y) := fun a => by
      rw [← hp12, hy.wt a, map_smul]
    have hcas' : casimirK ε (smE ε ρ) (p1 y) = (κ : ℂ) • p1 y := by
      rw [← comm_casimirK ε (smE ε ρ) p1 hp12, hyc, map_smul]
    have hfd : FiniteDimensional ℂ (F.map p1) := inferInstance
    exact ⟨p1 y, hm, ⟨hne, ⟨F.map p1, hfd, hst, Submodule.mem_map_of_mem hyF⟩, hwt, hcas'⟩⟩
end PositivityTheory.RgHe3
