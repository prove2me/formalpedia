-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_vanishing_of_distinct_planes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:48.661786+00:00
-- url     : https://prove2.me/submissions/d6fa6818-5fe8-4b9a-ac51-bdeb05eed929

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_6d.hex_d7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiserExpression_map
import Theorems.hex_97.hex_4c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiserExpression_eq_zero
import Theorems.hex_36.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_residue_field_factor
import Theorems.hex_cc.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_zero_mem_order_one
import Theorems.hex_1d.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_twisted_row_even
import Theorems.hex_ab.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_integral_primal_row
import Theorems.hex_54.hex_ce.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entries_monotone
import Theorems.hex_75.hex_ba.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_first_entry_monotone
import Theorems.hex_cf.hex_95.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_eq_expression
import Theorems.hex_bd.hex_3a.Thm_Formalism_CountingSumsFrames_Top_localizerVanishes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hPl : LocaliserNonzeroOffPlane) : Conclusion1 D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV g g' hg hg' hne
  obtain ⟨hp13, hr2, hrk, hn2, hnE⟩ := hH
  have hφ : ((IsLocalRing.residue O).comp (algebraMap (WF p n') O)) (p : WF p n') = 0 := by
    rw [RingHom.comp_apply, map_natCast, IsLocalRing.residue_eq_zero_iff]
    exact S.p_mem
  obtain ⟨ι, hι⟩ := exists_residue_field_factor _ hφ
  have hι' : ∀ x, ι (WittVector.constantCoeff x) = IsLocalRing.residue O (algebraMap (WF p n') O x) := hι
  obtain ⟨i0, c0, hi0, hc0, hne0⟩ := hPl p n' r k hrk g g' hg hg' hne
  have hn0 : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
  obtain ⟨s0, q0, hs0, hs0le⟩ : ∃ s0 q0 : ℤ, s0 = n' * q0 ∧ s0 ≤ Fr.fr 0 0 :=
    ⟨n' * (Fr.fr 0 0 / n'), Fr.fr 0 0 / n', rfl, Int.mul_ediv_self_le hn0.ne'⟩
  have hge : ∀ (j : ℕ) (l : Fin r), s0 ≤ Fr.fr (j : ℤ) l.val := fun j l =>
    le_trans hs0le (le_trans (frame_first_entry_monotone hV (by omega) j) (frame_entries_monotone hV j 0 l.val (Nat.zero_le _) l.2))
  have hlez : ∀ (j : ℕ) (l : Fin r), Fr.fr (j : ℤ) l.val ≤ zF Fr (j : ℤ) := fun j l =>
    frame_entries_monotone hV j l.val (r - 1) (by have := l.2; omega) (by omega)
  have hzz : ∀ j : ℕ, zF Fr (j : ℤ) ≤ zF Fr ((j : ℤ) + 1) := fun j => by
    have h1 := hV.2.2.2.1 (j : ℤ)
    have h2 := frame_entries_monotone hV ((j : ℤ) + 1) 0 (r - 1) (Nat.zero_le _) (by omega)
    unfold zF
    omega
  have hzge : ∀ j : ℕ, s0 ≤ zF Fr (j : ℤ) := fun j => le_trans (hge j ⟨0, by omega⟩) (hlez j ⟨0, by omega⟩)
  let pos : ℕ → Fin r → ℕ := fun j l => (Fr.fr (j : ℤ) l.val - s0).toNat
  let z : ℕ → ℕ := fun j => (zF Fr (j : ℤ) - s0).toNat
  let H : Matrix (Fin r) (Fin k) (GaloisField p n') :=
    fun i c => WittVector.constantCoeff ((g'⁻¹ * g) (Fin.castLE hrk i) c)
  let t : ℕ → Fin r → Fin r → MvPolynomial (TV n' k) (FF O) :=
    fun j l i => X (posOf n' (Fr.fr (j : ℤ) l.val), Fin.castLE hrk i)
  let _ : Algebra (GaloisField p n') (MvPolynomial (TV n' k) (FF O)) := (C.comp ι).toAlgebra
  have : Fintype (GaloisField p n') := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n') = p ^ n' := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n' (NeZero.ne n')]
  have core := Formalism.CountingSumsFrames.Top.localizerVanishes p (GaloisField p n') n' r k Fr.J hrk hcard z
    (fun j _ => by
      have h1 := hzz j
      have h2 := hzge j
      show (zF Fr (j : ℤ) - s0).toNat ≤ (zF Fr ((j + 1 : ℕ) : ℤ) - s0).toNat
      push_cast
      omega)
    (by
      have h1 := hV.2.1 0 (r - 1)
      have h2 := hzge 0
      show (zF Fr (Fr.J : ℤ) - s0).toNat = (zF Fr ((0 : ℕ) : ℤ) - s0).toNat + n'
      unfold zF at h2 ⊢
      simp only [zero_add, Nat.cast_zero] at h1 h2 ⊢
      omega)
    pos
    (fun j _ l => by
      have h1 := hlez j l
      show (Fr.fr (j : ℤ) l.val - s0).toNat ≤ (zF Fr (j : ℤ) - s0).toNat
      omega)
    H ⟨⟨i0.val, hi0⟩, c0, hc0, hne0⟩ (MvPolynomial (TV n' k) (FF O)) t
  show InWj S.w ((subst p n' O S.w n' r g').toRingHom (Rloc p n' O Fr g)) 1
  rw [localiser_eq_expression, localiserExpression_map]
  have e1 : (fun (j : ℕ) (l : Fin r) (b : Fin k) =>
      (subst p n' O S.w n' r g').toRingHom (xg p n' O n' g (Fr.fr (j : ℤ) l.val) b)) =
      fun (j : ℕ) (l : Fin r) (b : Fin k) => (MvPolynomial.map (algebraMap O (KK O)))
        (integralPrimalRow p n' O S.w r (g'⁻¹ * g) (Fr.fr (j : ℤ) l.val) b) := by
    funext j l b
    exact subst_twisted_row_even S.w r g hg' hnE _ (hV.2.2.2.2.1 j l.val l.2).2 b
  rw [e1, ← localiserExpression_map (MvPolynomial.map (algebraMap O (KK O)))]
  apply residue_zero_mem_order_one S
  rw [localiserExpression_map]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ex : (fun (j : ℕ) (l : Fin r) (b : Fin k) => (MvPolynomial.map (IsLocalRing.residue O))
        (integralPrimalRow p n' O S.w r (g'⁻¹ * g) (Fr.fr (j : ℤ) l.val) b)) =
      fun (j : ℕ) (l : Fin r) (b : Fin k) => Formalism.CountingSumsFrames.frameRow p r k
        (H.map (algebraMap (GaloisField p n') (MvPolynomial (TV n' k) (FF O)))) (pos j l) (t j l) b := by
    funext j l b
    have hmod : ∃ u : ℕ, pos j l = (Fr.fr (j : ℤ) l.val % (n' : ℤ)).toNat + n' * u := by
      have h1 := hge j l
      have h2 : 0 ≤ Fr.fr (j : ℤ) l.val / (n' : ℤ) - q0 := by
        have : q0 ≤ Fr.fr (j : ℤ) l.val / (n' : ℤ) := by
          rw [Int.le_ediv_iff_mul_le hn0]
          rw [hs0] at h1
          linarith [mul_comm (n' : ℤ) q0]
        omega
      refine ⟨(Fr.fr (j : ℤ) l.val / (n' : ℤ) - q0).toNat, ?_⟩
      have h3 := Int.emod_add_mul_ediv (Fr.fr (j : ℤ) l.val) (n' : ℤ)
      have h4 := Int.emod_nonneg (Fr.fr (j : ℤ) l.val) hn0.ne'
      have h5 : ((pos j l : ℕ) : ℤ) = Fr.fr (j : ℤ) l.val - s0 := Int.toNat_of_nonneg (by omega)
      have h6 : (((Fr.fr (j : ℤ) l.val % (n' : ℤ)).toNat + n' * (Fr.fr (j : ℤ) l.val / (n' : ℤ) - q0).toNat : ℕ) : ℤ) =
          Fr.fr (j : ℤ) l.val % (n' : ℤ) + n' * (Fr.fr (j : ℤ) l.val / (n' : ℤ) - q0) := by
        push_cast
        rw [Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h2]
      have : ((pos j l : ℕ) : ℤ) = (((Fr.fr (j : ℤ) l.val % (n' : ℤ)).toNat +
          n' * (Fr.fr (j : ℤ) l.val / (n' : ℤ) - q0).toNat : ℕ) : ℤ) := by
        rw [h5, h6, hs0]
        linarith
      exact_mod_cast this
    obtain ⟨u, hu⟩ := hmod
    rw [residue_integral_primal_row S hrk _ _ _ ι hι' (pos j l) u hu]
    simp only [Formalism.CountingSumsFrames.frameRow, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rfl
  have ee : (fun (j : ℕ) (l : Fin r) => p ^ (zF Fr (j : ℤ) - Fr.fr (j : ℤ) l.val).toNat) =
      fun (j : ℕ) (l : Fin r) => p ^ (z j - pos j l) := by
    funext j l
    have h1 := hge j l
    have h2 := hlez j l
    congr 1
    show (zF Fr (j : ℤ) - Fr.fr (j : ℤ) l.val).toNat = (zF Fr (j : ℤ) - s0).toNat - (Fr.fr (j : ℤ) l.val - s0).toNat
    omega
  have eQ : (fun j : ℕ => Qj Fr p (j : ℤ)) = fun j : ℕ => p ^ (z (j + 1) - z j) := by
    funext j
    have h1 := hzge j
    have h2 := hzz j
    unfold Qj
    congr 1
    show (zF Fr ((j : ℤ) + 1) - zF Fr (j : ℤ)).toNat = (zF Fr ((j + 1 : ℕ) : ℤ) - s0).toNat - (zF Fr (j : ℤ) - s0).toNat
    push_cast
    omega
  rw [ex, ee, eQ]
  apply localiserExpression_eq_zero hrk _ _ _ _ (fun j => by
    obtain ⟨u, hu⟩ := (hodd.pow : Odd (p ^ (z (j + 1) - z j)))
    exact ⟨u, by omega⟩)
  exact core
end Formalism.MainNotions.G.WittFrameLocaliserOrders
