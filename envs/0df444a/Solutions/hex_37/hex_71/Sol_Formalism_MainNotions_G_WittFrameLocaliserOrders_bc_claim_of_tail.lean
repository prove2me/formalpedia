-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_claim_of_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:26:09.329721+00:00
-- url     : https://prove2.me/submissions/d59e94fb-a179-464e-9d4d-162d485a5c5d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_10.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_zero
import Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_mul
import Theorems.hex_c3.hex_d6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_prod
import Theorems.hex_ad.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_tel
import Theorems.hex_df.hex_de.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_one
import Theorems.hex_d2.hex_3f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_of_isKey
import Theorems.hex_42.hex_ac.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_one
import Theorems.hex_7e.hex_d3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_mul
import Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_pow
import Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod
import Theorems.hex_65.hex_12.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gen_mul
import Theorems.hex_e4.hex_ae.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gen_one
import Theorems.hex_bd.hex_79.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gen_mono
import Theorems.hex_9b.hex_40.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_Phi_rho
import Theorems.hex_23.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_Phi_add
import Theorems.hex_2a.hex_39.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_absorb
import Theorems.hex_0e.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_Del
import Theorems.hex_8b.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_Dtop
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hL : Conclusion2 D) (hK : PointsLemma D) (hT : bc_RestTail D) : DifferenceClaimInCoordinates D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV Q hQ g hg c' o mu la τ hτ hτT hlev hmu hla
  have hn : Even n' := hH.2.2.2.2
  have hrk : r ≤ k := hH.2.2.1
  have hr1 : 1 ≤ r := by have := hH.2.1; omega
  have hDl : ∀ j : ℕ, bc_IT Fr (subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ))) :=
    fun j => bc_IT_Del S.w Fr hV hn hrk hg j
  have hDt : ∀ s : ℤ, bc_IT Fr (subst p n' O S.w n' r g (Dtop p n' O Fr hrk g s)) :=
    fun s => bc_IT_Dtop S.w Fr hV hn hr1 hrk hg s
  have hDD : bc_IT Fr (subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g 1)) := by
    unfold DtopProd
    rw [map_prod]
    exact bc_IT_prod _ _ fun s _ => by rw [map_pow]; exact bc_IT_pow (hDt _) 1
  have hwne : algebraMap O (KK O) S.w ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).2 S.w_irr.ne_zero
  have hw1 : (C (algebraMap O (KK O) S.w) : MvPolynomial (TV n' k) (KK O)) * C (wInv S.w) = 1 := by
    rw [← C_mul, wInv, mul_inv_cancel₀ hwne, C_1]
  have hD1 : ∀ v : TV n' k, IsNormal r v → v.1 ∈ Fr.TT →
      C (algebraMap O (KK O) S.w) * X v * subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g 1) ∈
        AddSubmonoid.closure (bc_agen S.w Fr Q g 1 0) := by
    rintro ⟨s, b⟩ hN hs
    obtain ⟨n, ka, ka0, H, hc, heq⟩ := hK p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg s hs b hN
    have hsplit : subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g 1) =
        subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s.val : ℤ)) *
          ∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ)) := by
      unfold DtopProd
      simp only [pow_one]
      rw [map_prod, Finset.mul_prod_erase Fr.TT (fun s' => subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ))) hs]
    have hrest : bc_IT Fr (∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ))) :=
      bc_IT_prod _ _ fun s' _ => hDt _
    have hsum : C (algebraMap O (KK O) S.w) * X (s, b) * subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g 1) =
        ∑ i, ka0 i * (MvPolynomial.map (algebraMap O (KK O)) (H i) *
          ∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ))) := by
      rw [hsplit]
      have e1 : C (algebraMap O (KK O) S.w) * X (s, b) * (subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s.val : ℤ)) *
          ∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ))) =
          C (algebraMap O (KK O) S.w) * (X (s, b) * subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s.val : ℤ))) *
          ∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ)) := by ring
      rw [e1, heq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (MvPolynomial.map (algebraMap O (KK O)) (H i) * ka0 i *
        ∏ s' ∈ Fr.TT.erase s, subst p n' O S.w n' r g (Dtop p n' O Fr hrk g (s'.val : ℤ))) * hw1
    rw [hsum]
    refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨ka0 i, _,
      isKeyProduct_of_isKey S.w Fr Q g (hc i).1 (hc i).2.2.1 (hc i).2.2.2.1,
      bc_IT_mul ⟨H i, fun v hv => ?_, (hc i).2.2.2.2, rfl⟩ hrest, rfl⟩
    have h1 := (hc i).2.1 v hv
    unfold IsNormal
    rw [if_pos h1.1]
    have := h1.2
    omega

  have hmul := bc_gen_mul S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
  have hone := bc_gen_one S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
  have hmono := bc_gen_mono S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
  have ha : ∀ l ∈ (Finset.univ : Finset (Fin τ.n)), τ.ka0 l ∈ AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ))) (τ.o l, 0) 0) := by
    intro l _
    refine AddSubmonoid.subset_closure ⟨0, τ.o l, 0, τ.ka0 l, 0, fun _ => 0, 1,
      isKeyProduct_of_isKey S.w Fr Q g (hτ.1 l) (hτT.1 l).1 (hτT.1 l).2, bc_IT_one, fun v hv => by simp at hv, by simp, le_rfl,
      by simp, by simp, fun j _ => by simp, by simp⟩
  have hb : ∀ l ∈ (Finset.univ : Finset (Fin τ.n)), subst p n' O S.w n' r g (τ.ka l) - τ.ka0 l ∈
      AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ))) (τ.o l, 0) 1) :=
    fun l _ => hT p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg _ _ _ (hτ.1 l) (hτT.1 l).1 (hτT.1 l).2
  have hR0 : subst p n' O S.w n' r g (R0 p n' O Fr g) ∈ AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
        (0, fun j : ℕ => alpha p Fr k (j : ℤ)) 0) := by
    refine AddSubmonoid.subset_closure ⟨0, 0, 0, 1, 0, fun j : ℕ => alpha p Fr k (j : ℤ), 1, isKeyProduct_one S.w Fr Q g,
      bc_IT_one, fun v hv => by simp at hv, by simp, le_rfl, by simp, by simp, fun j _ => by simp, ?_⟩
    unfold R0
    simp [map_prod, map_pow]
  have hR1 : subst p n' O S.w n' r g (Rloc p n' O Fr g) - subst p n' O S.w n' r g (R0 p n' O Fr g) ∈
      AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
        (0, fun j : ℕ => alpha p Fr k (j : ℤ)) 1) := by
    obtain ⟨n, e, ex, nu, H, hc, heq⟩ := hL p n' r k O S hO hH Fr L₁ N₁ hV g hg
    rw [← map_sub, heq]
    refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨e i, 0, e i, 1, nu i, ex i,
      MvPolynomial.map (algebraMap O (KK O)) (H i), isKeyProduct_one S.w Fr Q g,
      ⟨H i, fun v hv => ?_, (hc i).2.2.2.2.1, rfl⟩, (hc i).2.1, by simp, (hc i).1, (hc i).2.2.1,
      le_trans (hc i).2.2.1 (Nat.le_mul_of_pos_left _ (by omega)), fun j hj => ?_, by ring⟩
    · have h1 := (hc i).2.2.2.1 v hv
      unfold IsNormal
      rw [if_pos h1.1]
      have := h1.2
      omega
    · have := (hc i).2.2.2.2.2 j hj
      simp only
      omega
  have hX0 := bc_gr_prod hmul hone Finset.univ τ.ka0 (fun l => ((τ.o l, 0) : ℕ × (ℕ → ℕ))) ha
  have hXt := bc_gr_tel hmul hone hmono Finset.univ τ.ka0 (fun l => subst p n' O S.w n' r g (τ.ka l) - τ.ka0 l)
    (fun l => ((τ.o l, 0) : ℕ × (ℕ → ℕ))) ha hb
  have hY0 := bc_gr_prod hmul hone (Finset.range c') (fun _ => subst p n' O S.w n' r g (R0 p n' O Fr g))
    (fun _ => ((0, fun j : ℕ => alpha p Fr k (j : ℤ)) : ℕ × (ℕ → ℕ))) (fun _ _ => hR0)
  have hYt := bc_gr_tel hmul hone hmono (Finset.range c') (fun _ => subst p n' O S.w n' r g (R0 p n' O Fr g))
    (fun _ => subst p n' O S.w n' r g (Rloc p n' O Fr g) - subst p n' O S.w n' r g (R0 p n' O Fr g))
    (fun _ => ((0, fun j : ℕ => alpha p Fr k (j : ℤ)) : ℕ × (ℕ → ℕ))) (fun _ _ => hR0) (fun _ _ => hR1)
  simp only [add_sub_cancel, Finset.prod_const, Finset.card_range] at hXt hYt hY0
  have hX : ∏ l, subst p n' O S.w n' r g (τ.ka l) ∈ AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
        (∑ l, ((τ.o l, 0) : ℕ × (ℕ → ℕ))) 0) := by
    have := add_mem hX0 (AddSubmonoid.closure_mono (hmono _) hXt)
    simpa using this
  have hdiff : (∏ l, subst p n' O S.w n' r g (τ.ka l)) * (subst p n' O S.w n' r g (Rloc p n' O Fr g)) ^ c' -
      (∏ l, τ.ka0 l) * (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c' ∈ AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
        (∑ l, τ.o l, fun j : ℕ => alpha p Fr k (j : ℤ) * c') 1) := by
    have e1 := bc_gr_mul hmul hX hYt
    have e2 := bc_gr_mul hmul hXt hY0
    have hidx : (∑ l, ((τ.o l, 0) : ℕ × (ℕ → ℕ))) +
        ∑ _t ∈ Finset.range c', ((0, fun j : ℕ => alpha p Fr k (j : ℤ)) : ℕ × (ℕ → ℕ)) =
        (∑ l, τ.o l, fun j : ℕ => alpha p Fr k (j : ℤ) * c') := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · funext j
        simp [Prod.snd_sum, mul_comm]
    rw [hidx] at e1 e2
    have hid : (∏ l, subst p n' O S.w n' r g (τ.ka l)) * (subst p n' O S.w n' r g (Rloc p n' O Fr g)) ^ c' -
      (∏ l, τ.ka0 l) * (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c' =
      (∏ l, subst p n' O S.w n' r g (τ.ka l)) * ((subst p n' O S.w n' r g (Rloc p n' O Fr g)) ^ c' -
        (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c') +
      (∏ l, subst p n' O S.w n' r g (τ.ka l) - ∏ l, τ.ka0 l) * (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c' := by
      ring
    rw [hid]
    exact add_mem (by simpa using e1) (by simpa using e2)
  have hsubN : ((o + c' - 1 - τ.level : ℕ) : ℤ) = (o : ℤ) + c' - 1 - τ.level := by omega
  have hmuN : (2 * Q + 1) * (o + c' - 1 - τ.level) ≤ mu := by
    have : (((2 * Q + 1) * (o + c' - 1 - τ.level) : ℕ) : ℤ) ≤ mu := by
      rw [Nat.cast_mul, hsubN]; push_cast; exact hmu
    exact_mod_cast this
  have hlaN : o + c' - 1 - τ.level ≤ la := by omega
  have hPhi : bc_Phi S.w Fr Q g hrk c' o mu la τ.level (C (algebraMap O (KK O) (S.w ^ τ.i)) *
      ((∏ l, subst p n' O S.w n' r g (τ.ka l)) * (subst p n' O S.w n' r g (Rloc p n' O Fr g)) ^ c' -
        (∏ l, τ.ka0 l) * (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c') *
      (∏ j ∈ Finset.range Fr.J, (subst p n' O S.w n' r g (Del p n' O Fr g j)) ^ la) *
      subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g mu) * MvPolynomial.map (algebraMap O (KK O)) τ.h) := by
    refine AddSubmonoid.closure_induction (motive := fun z _ =>
      bc_Phi S.w Fr Q g hrk c' o mu la τ.level (C (algebraMap O (KK O) (S.w ^ τ.i)) * z *
      (∏ j ∈ Finset.range Fr.J, (subst p n' O S.w n' r g (Del p n' O Fr g j)) ^ la) *
      subst p n' O S.w n' r g (DtopProd p n' O Fr hrk g mu) * MvPolynomial.map (algebraMap O (KK O)) τ.h))
      ?_ ?_ ?_ hdiff
    · intro γ hγ
      exact bc_absorb S.w Fr Q g hrk c' o mu la τ.level hDl hDD hD1 τ.i (∑ l, τ.o l) rfl
        ⟨τ.h, hτ.2, hτT.2, rfl⟩ hmuN hlaN _ (fun _ => rfl) hγ
    · simp only [mul_zero, zero_mul]
      exact bc_Phi_rho S.w Fr Q g hrk c' o mu la τ.level (inWj_zero _)
    · intro z1 z2 _ _ h1 h2
      have := bc_Phi_add S.w Fr Q g hrk c' o mu la τ.level h1 h2
      convert this using 1
      ring
  obtain ⟨l, ρ, hρ, heq, hl⟩ := hPhi
  refine ⟨l.length, fun t => l[t.1].1, fun t => l[t.1].2.1, fun t => l[t.1].2.2, ρ, hρ, ?_,
    fun t => hl _ (List.getElem_mem t.2)⟩
  rw [heq, Fin.sum_univ_fun_getElem l (fun y => y.1.sym p n' S.w Fr hrk g c' y.2.1 y.2.2)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
