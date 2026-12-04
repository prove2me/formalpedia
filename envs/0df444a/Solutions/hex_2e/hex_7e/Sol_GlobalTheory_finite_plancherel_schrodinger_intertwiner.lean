-- Prove2me | solution 1 for GlobalTheory.finite_plancherel_schrodinger_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:09:16.673438+00:00
-- url     : https://prove2.me/submissions/166aa129-2860-4c4b-910a-65abea65e2f3

import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_5a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlancherelSchrodingerIntertwiner
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
∀ {X Aψ G : Type} [AddCommGroup X] [AddCommGroup Aψ] [AddCommGroup G] [Fintype G]
  (ψ : AddChar Aψ ℂ) (B : X → X → Aψ) (Λc : AddSubgroup X) (red : Λc →+ G)
  (T : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hs : X → (X → ℂ) → (X → ℂ)) (SB : (X → ℂ) → Prop) (Hd : X → Prop)
  (Th : (X → ℂ) → Prop) (ip : (X → ℂ) → (X → ℂ) → ℂ) (f₀ : X → ℂ) (Gd : G → ℂ),
  Function.Surjective red →
  (∀ t k y, B (t + k) y = B t y + B k y) →
  (∀ Ψ : X → ℂ, (∀ t, Ψ t ≠ 0 → t ∈ Λc) → (∀ t, ∀ u ∈ Λc, Ψ (t + Fintype.card G • u) = Ψ t) → SB Ψ) →
  (∀ Φ, SB Φ → ∀ x ∈ Λc, T (fun t => Φ (t + x)) = hs x (T Φ)) →
  (∀ Φ, SB Φ → ∀ y, Hd y → T (fun t => ψ (B t y) * Φ t) = hs y (T Φ)) →
  T (fun t => if t ∈ Λc then 1 else 0) = f₀ →
  (∀ x : Λc, red x ≠ 0 → ∃ y, Hd y ∧ (∀ k : Λc, red k = 0 → ψ (B k y) = 1) ∧ ψ (B x y) ≠ 1) →
  (∀ w (a : ℂ) (f₁ f₂ : X → ℂ), hs w (a • f₁ + f₂) = a • hs w f₁ + hs w f₂) →
  (∀ (a : ℂ) f₁ f₂, Th f₁ → Th f₂ → Th (a • f₁ + f₂)) →
  (∀ w f, Th f → Th (hs w f)) →
  (∀ (a : ℂ) f₁ f₂ g, Th f₁ → Th f₂ → Th g → ip (a • f₁ + f₂) g = a * ip f₁ g + ip f₂ g) →
  (∀ f g, Th f → Th g → ip g f = starRingEnd ℂ (ip f g)) →
  (∀ w f₁ f₂, Th f₁ → Th f₂ → ip (hs w f₁) (hs w f₂) = ip f₁ f₂) →
  Th f₀ → ip f₀ f₀ = 1 →
  ip (T fun t => if h : t ∈ Λc then Gd (red ⟨t, h⟩) else 0) (T fun t => if h : t ∈ Λc then Gd (red ⟨t, h⟩) else 0) =
    ((∑ g, ‖Gd g‖ ^ 2 : ℝ) : ℂ) / (Fintype.card G : ℂ) := by
  intro X Aψ G _ _ _ _ ψ B Λc red T hs SB Hd Th ip f₀ Gd hsurj hB hSB htr hmod hf₀ hwit hslin hThlin
    hThhs hiplin hipconj hiphs hThf₀ hip₀
  obtain ⟨rep, hrep⟩ : ∃ rep : G → Λc, ∀ c, red (rep c) = c :=
    ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
  obtain ⟨ind, hind⟩ : ∃ ind : G → X → ℂ, ∀ c t, ind c t =
      if h : t ∈ Λc then (if red ⟨t, h⟩ = c then (1:ℂ) else 0) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : G → X → ℂ, ∀ c, g c = T (ind c) := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχd⟩ : ∃ χ : X → G → ℂ, ∀ y c, χ y c = ψ (B (rep c) y) := ⟨_, fun _ _ => rfl⟩
  have hB0 : ∀ y, B 0 y = 0 := fun y => by simpa using hB 0 0 y
  have hBn : ∀ (m : ℕ) t y, B (m • t) y = m • B t y := by
    intro m t y
    induction m with
    | zero => simp [hB0]
    | succ m ih => rw [succ_nsmul, hB, ih, succ_nsmul]
  have hχ : ∀ y, (∀ k : Λc, red k = 0 → ψ (B k y) = 1) → ∀ t : Λc, ψ (B t y) = χ y (red t) := by
    intro y hy t
    have hk : red (t - rep (red t)) = 0 := by rw [map_sub, hrep, sub_self]
    have ht : (t : X) = ((t - rep (red t) : Λc) : X) + (rep (red t) : X) := by simp
    rw [ht, hB, AddChar.map_add_eq_mul, hy _ hk, one_mul, hχd]
  have hχpow : ∀ y, (∀ k : Λc, red k = 0 → ψ (B k y) = 1) → ∀ c, χ y c ^ Fintype.card G = 1 := by
    intro y hy c
    rw [hχd, ← AddChar.map_nsmul_eq_pow, ← hBn]
    have := hy (Fintype.card G • rep c) (by rw [map_nsmul, card_nsmul_eq_zero])
    simpa using this
  have hχnorm : ∀ y, (∀ k : Λc, red k = 0 → ψ (B k y) = 1) → ∀ c, ‖χ y c‖ = 1 :=
    fun y hy c => Complex.norm_eq_one_of_pow_eq_one (hχpow y hy c) Fintype.card_ne_zero
  have hχconj : ∀ y, (∀ k : Λc, red k = 0 → ψ (B k y) = 1) → ∀ c,
      starRingEnd ℂ (χ y c) * χ y c = 1 := by
    intro y hy c
    rw [Complex.conj_mul', hχnorm y hy c]; simp
  have hsep : ∀ c d, c ≠ d → ∃ y, Hd y ∧ (∀ k : Λc, red k = 0 → ψ (B k y) = 1) ∧ χ y c ≠ χ y d := by
    intro c d hcd
    obtain ⟨y, hHd, hy, hne⟩ := hwit (rep (c - d)) (by rw [hrep]; exact sub_ne_zero.mpr hcd)
    refine ⟨y, hHd, hy, fun heq => hne ?_⟩
    have h1 := hχ y hy (rep (c - d) + rep d)
    have hr : red (rep (c - d) + rep d) = c := by rw [map_add, hrep, hrep, sub_add_cancel]
    rw [hr, AddSubgroup.coe_add, hB, AddChar.map_add_eq_mul, ← hχd y d, heq] at h1
    have h0 : χ y d ≠ 0 := fun h => by simpa [h] using hχnorm y hy d
    exact mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  have hSBind : ∀ c, SB (ind c) := by
    intro c
    apply hSB
    · intro t ht
      by_contra hmem
      exact ht (by rw [hind, dif_neg hmem])
    · intro t u hu
      have hnu : Fintype.card G • u ∈ Λc := Λc.nsmul_mem hu _
      by_cases ht : t ∈ Λc
      · have ht' : t + Fintype.card G • u ∈ Λc := Λc.add_mem ht hnu
        have he : red ⟨t + Fintype.card G • u, ht'⟩ = red ⟨t, ht⟩ := by
          have : (⟨t + Fintype.card G • u, ht'⟩ : Λc) = ⟨t, ht⟩ + Fintype.card G • ⟨u, hu⟩ :=
            Subtype.ext (by simp)
          rw [this, map_add, map_nsmul, card_nsmul_eq_zero, add_zero]
        rw [hind, hind, dif_pos ht, dif_pos ht', he]
      · have ht' : t + Fintype.card G • u ∉ Λc := fun h => ht (by simpa using Λc.sub_mem h hnu)
        rw [hind, hind, dif_neg ht, dif_neg ht']
  have hmodg : ∀ y, Hd y → (∀ k : Λc, red k = 0 → ψ (B k y) = 1) → ∀ c,
      hs y (g c) = χ y c • g c := by
    intro y hHd hy c
    rw [hg, ← hmod (ind c) (hSBind c) y hHd, ← map_smul]
    congr 1
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hind]
    by_cases ht : t ∈ Λc
    · rw [dif_pos ht]
      by_cases hr : red ⟨t, ht⟩ = c
      · rw [if_pos hr, mul_one, mul_one, ← hr]; exact hχ y hy ⟨t, ht⟩
      · rw [if_neg hr]; simp
    · rw [dif_neg ht]; simp
  have htrg : ∀ c, hs (rep c) (g c) = g 0 := by
    intro c
    rw [hg, hg, ← htr (ind c) (hSBind c) (rep c) (rep c).2]
    congr 1
    funext t
    rw [hind, hind]
    by_cases ht : t ∈ Λc
    · have ht' : t + (rep c : X) ∈ Λc := Λc.add_mem ht (rep c).2
      have he : red ⟨t + rep c, ht'⟩ = red ⟨t, ht⟩ + c := by
        have : (⟨t + rep c, ht'⟩ : Λc) = ⟨t, ht⟩ + rep c := Subtype.ext (by simp)
        rw [this, map_add, hrep]
      rw [dif_pos ht, dif_pos ht', he]
      simp
    · have ht' : t + (rep c : X) ∉ Λc := fun h => ht (by simpa using Λc.sub_mem h (rep c).2)
      rw [dif_neg ht, dif_neg ht']
  have hTh0 : Th 0 := by simpa using hThlin (-1) f₀ f₀ hThf₀ hThf₀
  have hThsmul : ∀ a f, Th f → Th (a • f) := fun a f hf => by simpa using hThlin a f 0 hf hTh0
  have hhs0 : ∀ w, hs w 0 = 0 := fun w => by simpa using hslin w 1 0 0
  have hThsum : ∀ (a : G → ℂ) (s : Finset G), (∀ c ∈ s, Th (g c)) → Th (∑ c ∈ s, a c • g c) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hTh0
    | @insert d s hds ih =>
      intro h
      rw [Finset.sum_insert hds]
      exact hThlin _ _ _ (h d (Finset.mem_insert_self _ _))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
  have hsSum : ∀ w (a : G → ℂ) (s : Finset G),
      hs w (∑ c ∈ s, a c • g c) = ∑ c ∈ s, a c • hs w (g c) := by
    intro w a s
    induction s using Finset.induction_on with
    | empty => simpa using hhs0 w
    | @insert d s hds ih => rw [Finset.sum_insert hds, Finset.sum_insert hds, hslin, ih]
  have hf0sum : f₀ = ∑ c, g c := by
    rw [← hf₀]
    simp only [hg]
    rw [← map_sum]
    congr 1
    funext t
    rw [Finset.sum_apply]
    simp only [hind]
    by_cases ht : t ∈ Λc
    · simp [ht]
    · simp [ht]
  have hΦsum : (T fun t => if h : t ∈ Λc then Gd (red ⟨t, h⟩) else 0) = ∑ c, Gd c • g c := by
    simp only [hg, ← map_smul]
    rw [← map_sum]
    congr 1
    funext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hind]
    by_cases ht : t ∈ Λc
    · simp [ht]
    · simp [ht]
  have hThg : ∀ c, Th (g c) := by
    intro c
    have key : ∀ S : Finset G, c ∉ S →
        ∃ a : G → ℂ, a c = 1 ∧ (∀ e ∈ S, a e = 0) ∧ Th (∑ e, a e • g e) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨fun _ => 1, rfl, by simp, by simpa [hf0sum] using hThf₀⟩
      | @insert d S hdS ih =>
        intro hc
        have hcS : c ∉ S := fun h => hc (Finset.mem_insert_of_mem h)
        have hcd : c ≠ d := fun h => hc (h ▸ Finset.mem_insert_self d S)
        obtain ⟨a, ha1, ha0, hTh⟩ := ih hcS
        obtain ⟨y, hHd, hy, hne⟩ := hsep c d hcd
        have hk : χ y c - χ y d ≠ 0 := sub_ne_zero.mpr hne
        refine ⟨fun e => a e * ((χ y e - χ y d) / (χ y c - χ y d)), ?_, ?_, ?_⟩
        · show a c * ((χ y c - χ y d) / (χ y c - χ y d)) = 1
          rw [ha1, one_mul, div_self hk]
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · simp
          · simp [ha0 e he]
        · have hrw : ∑ e, (a e * ((χ y e - χ y d) / (χ y c - χ y d))) • g e =
              (χ y c - χ y d)⁻¹ • hs y (∑ e, a e • g e) +
                (-(χ y d) / (χ y c - χ y d)) • ∑ e, a e • g e := by
            rw [hsSum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hmodg y hHd hy e, smul_smul, smul_smul, smul_smul, ← add_smul]
            congr 1
            field_simp
            ring
          rw [hrw]
          exact hThlin _ _ _ (hThhs y _ hTh) (hThsmul _ _ hTh)
    obtain ⟨a, ha1, ha0, hTh⟩ := key (Finset.univ.erase c) (by simp)
    have : ∑ e, a e • g e = g c := by
      rw [Finset.sum_eq_single c]
      · rw [ha1, one_smul]
      · intro e _ he; rw [ha0 e (by simp [he]), zero_smul]
      · simp
    rwa [this] at hTh
  have hip0 : ∀ h, Th h → ip 0 h = 0 := fun h hh => by simpa using hiplin 1 0 0 h hTh0 hTh0 hh
  have hipsL : ∀ a f h, Th f → Th h → ip (a • f) h = a * ip f h := fun a f h hf hh => by
    simpa [hip0 h hh] using hiplin a f 0 h hf hTh0 hh
  have hipsR : ∀ a f h, Th f → Th h → ip f (a • h) = starRingEnd ℂ a * ip f h :=
    fun a f h hf hh => by
      rw [hipconj (a • h) f (hThsmul a h hh) hf, hipsL a h f hh hf, map_mul, ← hipconj h f hh hf]
  have hipsumL : ∀ h, Th h → ∀ (a : G → ℂ) (s : Finset G),
      ip (∑ c ∈ s, a c • g c) h = ∑ c ∈ s, a c * ip (g c) h := by
    intro h hh a s
    induction s using Finset.induction_on with
    | empty => simpa using hip0 h hh
    | @insert d s hds ih =>
      rw [Finset.sum_insert hds, Finset.sum_insert hds,
        hiplin _ _ _ _ (hThg d) (hThsum a s fun c _ => hThg c) hh, ih]
  have horth : ∀ c d, c ≠ d → ip (g c) (g d) = 0 := by
    intro c d hcd
    obtain ⟨y, hHd, hy, hne⟩ := hsep c d hcd
    have h1 := hiphs y (g c) (g d) (hThg c) (hThg d)
    rw [hmodg y hHd hy c, hmodg y hHd hy d, hipsL _ _ _ (hThg c) (hThsmul _ _ (hThg d)),
      hipsR _ _ _ (hThg c) (hThg d)] at h1
    have hk : χ y c * starRingEnd ℂ (χ y d) ≠ 1 := by
      intro h
      apply hne
      have := congrArg (· * χ y d) h
      simp only [mul_assoc, hχconj y hy d, mul_one, one_mul] at this
      exact this
    have : (1 - χ y c * starRingEnd ℂ (χ y d)) * ip (g c) (g d) = 0 := by
      linear_combination (-1 : ℂ) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm hk
    · exact h
  have hdiag : ∀ c, ip (g c) (g c) = ip (g 0) (g 0) := by
    intro c
    rw [← htrg c, hiphs _ _ _ (hThg c) (hThg c)]
  have hgram : ∀ a b : G → ℂ, ip (∑ e, a e • g e) (∑ e, b e • g e) =
      (∑ e, a e * starRingEnd ℂ (b e)) * ip (g 0) (g 0) := by
    intro a b
    have hS : Th (∑ e, b e • g e) := hThsum b _ fun c _ => hThg c
    rw [hipsumL _ hS a Finset.univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hipconj _ _ hS (hThg e), hipsumL _ (hThg e) b Finset.univ,
      Finset.sum_eq_single e (fun d _ hde => by rw [horth d e hde, mul_zero]) (by simp),
      map_mul, hdiag e, ← hipconj _ _ (hThg 0) (hThg 0)]
    ring
  have hD : ip (g 0) (g 0) = 1 / (Fintype.card G : ℂ) := by
    have h1 := hgram (fun _ => 1) (fun _ => 1)
    simp only [one_smul, map_one, mul_one, Finset.sum_const, Finset.card_univ] at h1
    rw [← hf0sum, hip₀] at h1
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [eq_div_iff hc]
    rw [h1]; simp [mul_comm]
  rw [hΦsum, hgram, hD]
  have hn : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hn, Complex.ofReal_sum]
  ring
end GlobalTheory
