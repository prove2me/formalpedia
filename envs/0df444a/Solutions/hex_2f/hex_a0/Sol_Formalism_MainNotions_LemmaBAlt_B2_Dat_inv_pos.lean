-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Dat.inv_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:30.277371+00:00
-- url     : https://prove2.me/submissions/06aef33d-d704-43ff-983d-ce6a2551c29c

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_ce.hex_08.Thm_Formalism_MainNotions_LemmaBAlt_B2_card_split
import Theorems.hex_1b.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_card_le
import Theorems.hex_45.hex_fa.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_erase_ca
import Theorems.hex_ae.hex_00.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_erase_na
import Theorems.hex_27.hex_70.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_insert_ca
import Theorems.hex_d5.hex_fe.Thm_Formalism_MainNotions_LemmaBAlt_B2_Jp_insert_na
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_f1.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_mono
import Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_term
import Theorems.hex_91.hex_6b.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_rise_pos
import Theorems.hex_77.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_fall_pos
import Theorems.hex_79.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_eq
import Theorems.hex_e2.hex_43.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_card_pos
import Theorems.hex_ab.hex_a7.Thm_Formalism_MainNotions_LemmaBAlt_B2_ordWedge
import Theorems.hex_78.hex_98.Thm_Formalism_MainNotions_LemmaBAlt_B2_ordContr
import Theorems.hex_ee.hex_8d.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedge_tan
import Theorems.hex_41.hex_83.Thm_Formalism_MainNotions_LemmaBAlt_B2_contr_tan
import Theorems.hex_26.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedge_pl
import Theorems.hex_cd.hex_18.Thm_Formalism_MainNotions_LemmaBAlt_B2_contr_pl
import Theorems.hex_6e.hex_b1.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_extOne
import Theorems.hex_69.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar0
import Theorems.hex_0a.hex_93.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar1
import Theorems.hex_d8.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar2
import Theorems.hex_03.hex_ef.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar3
import Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_hst2
import Theorems.hex_4f.hex_8f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_vec_of_rise
import Theorems.hex_c9.hex_70.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_vec_of_fall
import Theorems.hex_87.hex_15.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_o_succ
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)
namespace Formalism.MainNotions.LemmaBAlt.B2.Dat
theorem _root_.solution (hc : 1 ≤ c) (h0 : d.hs 0 = 0) : ∀ j, j ≤ N →
    (∀ w, (∀ i, i < j → w ≤ d.om i) → ∀ J,
      Ord wv (d.o j + (min (d.hs j) r - (Jp J).card) * w) (d.Kf c j J)) ∧
    ∀ J, weightedHomogeneousComponent wv (d.o j) (d.Kf c j J) = d.pl c j (Jp J) * d.tn c j (Jt J) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun w _ J m hm => ?_, fun J => ?_⟩
    · exfalso; simp [o, h0] at hm
    · have h00 : d.o 0 = 0 := by simp [o]
      rw [h00]
      exact cmp_extOne (wv := wv) (R := R) J
  | succ j ih =>
    intro hj
    obtain ⟨ihA, ihD⟩ := ih (by omega)
    have hjN : j < N := by omega
    have hpos := d.hpos j hjN
    have A' := ihA (d.om j + 1) (fun i hi => d.hom i j hi hjN)
    have A0 : ∀ J, Ord wv (d.o j) (d.Kf c j J) := fun J => (A' J).mono (Nat.le_add_right _ _)
    have hcardK : ∀ J, d.Kf c j J ≠ 0 → J.card = d.hs j := KG_card_pos hc d.x h0 d.hst2 j
    have hcardT : ∀ J'', d.tn c j J'' ≠ 0 → J''.card = d.hs j - r :=
      KG_card_pos hc _ (by simp [h0]) (fun j => by have := d.hst2 j; omega) j
    have hs2 := d.hst2 j
    have ho := d.o_succ j
    rcases lt_trichotomy (d.hs j) (d.hs (j + 1)) with h1 | h1 | h1
    · have hv := d.vec_of_rise h1
      have hxp : ∀ a, IsW wv (d.x j (Fin.castAdd K a)) 0 := fun a => by
        have := d.hxp j a; rwa [if_pos hv] at this
      have hxt : ∀ b, IsW wv (d.x j (Fin.natAdd r b)) (d.om j) := fun b => by
        have := d.hxt j b; rwa [if_pos hv] at this
      have hK : d.Kf c (j + 1) = wedgeR (d.x j) (d.Kf c j) := KG_rise_pos hc h1
      by_cases h2 : d.hs j < r
      · have hcost : d.cost j = 0 := by rw [cost, if_neg (by omega)]
        have hpl : d.pl c (j + 1) = wedgeR (fun a => d.x j (Fin.castAdd K a)) (d.pl c j) :=
          KG_rise_pos hc (by show min _ _ < min _ _; omega)
        have htn : d.tn c (j + 1) = d.tn c j := KG_eq (by show _ - _ = _ - _; omega)
        have htz : ∀ J'', J'' ≠ ∅ → d.tn c j J'' = 0 := fun J'' hJ => by
          by_contra hne
          have := hcardT J'' hne
          exact hJ (Finset.card_eq_zero.mp (by omega))
        refine ⟨fun w hw J => ?_, fun J => ?_⟩
        · have hwom := hw j (Nat.lt_succ_self j)
          rw [hK, ho, hcost]
          refine ordWedge (fun a ha e => ?_) (fun b hb e => ?_)
          · refine Ord.term (hxp a) (A' _) ?_
            rw [Jp_erase_ca, Finset.card_erase_of_mem ha]
            have h3 := Finset.card_pos.mpr ⟨a, ha⟩
            have := ar0 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - ((Jp J).card - 1))
              (by omega) hwom
            omega
          · refine Ord.term (hxt b) (A' _) ?_
            rw [Jp_erase_na]
            have := ar1 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - (Jp J).card)
              (by omega) hwom
            omega
        · rw [hK, hpl, htn, ho, hcost]
          exact wedge_pl ihD hxp (fun J b hb e => Ord.term (hxt b) (A0 _) (by omega)) htz J
      · have hcost : d.cost j = d.om j := by rw [cost, if_pos (by omega)]
        have hpl : d.pl c (j + 1) = d.pl c j := KG_eq (by show min _ _ = min _ _; omega)
        have htn : d.tn c (j + 1) = wedgeR (fun b => d.x j (Fin.natAdd r b)) (d.tn c j) :=
          KG_rise_pos hc (by show _ - _ < _ - _; omega)
        refine ⟨fun w hw J => ?_, fun J => ?_⟩
        · have hwom := hw j (Nat.lt_succ_self j)
          rw [hK, ho, hcost]
          refine ordWedge (fun a ha e => ?_) (fun b hb e => ?_)
          · refine Ord.term (hxp a) (A' _) ?_
            rw [Jp_erase_ca, Finset.card_erase_of_mem ha]
            have h3 := Finset.card_pos.mpr ⟨a, ha⟩
            have h4 := Jp_card_le J
            have := ar2 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - ((Jp J).card - 1))
              (by omega) hwom
            omega
          · refine Ord.term (hxt b) (A' _) ?_
            rw [Jp_erase_na]
            have := ar0 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - (Jp J).card)
              (by omega) hwom
            omega
        · rw [hK, hpl, htn, ho, hcost]
          refine wedge_tan ihD hxt (fun J a ha e => Ord.term (hxp a) (A' _) ?_) J
          rw [Jp_erase_ca, Finset.card_erase_of_mem ha]
          have h3 := Finset.card_pos.mpr ⟨a, ha⟩
          have h4 := Jp_card_le J
          have := ar3 (d := min (d.hs j) r - ((Jp J).card - 1)) (om := d.om j) (by omega)
          omega
    · have hcost : d.cost j = 0 := by rw [cost, if_neg (by omega)]
      have hK : d.Kf c (j + 1) = d.Kf c j := KG_eq h1
      have hpl : d.pl c (j + 1) = d.pl c j := KG_eq (by show min _ _ = min _ _; omega)
      have htn : d.tn c (j + 1) = d.tn c j := KG_eq (by show _ - _ = _ - _; omega)
      refine ⟨fun w hw J => ?_, fun J => ?_⟩
      · rw [hK, ho, hcost, ← h1, zero_add]
        exact ihA w (fun i hi => hw i (by omega)) J
      · rw [hK, hpl, htn, ho, hcost, zero_add]
        exact ihD J
    · have hv := d.vec_of_fall h1
      have hxp : ∀ a, IsW wv (d.x j (Fin.castAdd K a)) (d.om j) := fun a => by
        have := d.hxp j a; rwa [if_neg hv] at this
      have hxt : ∀ b, IsW wv (d.x j (Fin.natAdd r b)) 0 := fun b => by
        have := d.hxt j b; rwa [if_neg hv] at this
      have hK : d.Kf c (j + 1) = contrR (d.x j) (d.Kf c j) := KG_fall_pos hc h1
      by_cases h2 : r < d.hs j
      · have hcost : d.cost j = 0 := by rw [cost, if_neg (by omega)]
        have hpl : d.pl c (j + 1) = d.pl c j := KG_eq (by show min _ _ = min _ _; omega)
        have htn : d.tn c (j + 1) = contrR (fun b => d.x j (Fin.natAdd r b)) (d.tn c j) :=
          KG_fall_pos hc (by show _ - _ < _ - _; omega)
        refine ⟨fun w hw J => ?_, fun J => ?_⟩
        · have hwom := hw j (Nat.lt_succ_self j)
          rw [hK, ho, hcost]
          refine ordContr (fun a ha e => ?_) (fun b hb e => ?_)
          · refine Ord.term (hxp a) (A' _) ?_
            rw [Jp_insert_ca, Finset.card_insert_of_notMem ha]
            have := ar1 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - ((Jp J).card + 1))
              (by omega) hwom
            omega
          · refine Ord.term (hxt b) (A' _) ?_
            rw [Jp_insert_na]
            have := ar0 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - (Jp J).card)
              (by omega) hwom
            omega
        · rw [hK, hpl, htn, ho, hcost]
          exact contr_tan ihD hxt (fun J a ha e => Ord.term (hxp a) (A0 _) (by omega)) J
      · have hcost : d.cost j = d.om j := by rw [cost, if_pos (by omega)]
        have hpl : d.pl c (j + 1) = contrR (fun a => d.x j (Fin.castAdd K a)) (d.pl c j) :=
          KG_fall_pos hc (by show min _ _ < min _ _; omega)
        have htn : d.tn c (j + 1) = d.tn c j := KG_eq (by show _ - _ = _ - _; omega)
        have htz : ∀ J'', J'' ≠ ∅ → d.tn c j J'' = 0 := fun J'' hJ => by
          by_contra hne
          have := hcardT J'' hne
          exact hJ (Finset.card_eq_zero.mp (by omega))
        have hoffT : ∀ (J : Finset (Fin (r + K))) (b : Fin K), b ∉ Jt J → d.Kf c j (insert (Fin.natAdd r b) J) ≠ 0 →
            (Jp J).card + 1 ≤ d.hs j := fun J b hb hne => by
          have h5 := hcardK _ hne
          rw [Finset.card_insert_of_notMem (by simpa using hb), card_split] at h5
          omega
        refine ⟨fun w hw J => ?_, fun J => ?_⟩
        · have hwom := hw j (Nat.lt_succ_self j)
          rw [hK, ho, hcost]
          refine ordContr (fun a ha e => ?_) (fun b hb e => ?_)
          · refine Ord.term (hxp a) (A' _) ?_
            rw [Jp_insert_ca, Finset.card_insert_of_notMem ha]
            have := ar0 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - ((Jp J).card + 1))
              (by omega) hwom
            omega
          · by_cases hne : d.Kf c j (insert (Fin.natAdd r b) J) = 0
            · rw [hne, mul_zero]; exact Ord.zero _
            · have h5 := hoffT J b hb hne
              refine Ord.term (hxt b) (A' _) ?_
              rw [Jp_insert_na]
              have := ar2 (d' := min (d.hs (j + 1)) r - (Jp J).card) (d := min (d.hs j) r - (Jp J).card)
                (by omega) hwom
              omega
        · rw [hK, hpl, htn, ho, hcost]
          refine contr_pl ihD hxp (fun J b hb e => ?_) htz J
          by_cases hne : d.Kf c j (insert (Fin.natAdd r b) J) = 0
          · rw [hne, mul_zero]; exact Ord.zero _
          · have h5 := hoffT J b hb hne
            refine Ord.term (hxt b) (A' _) ?_
            rw [Jp_insert_na]
            have := ar3 (d := min (d.hs j) r - (Jp J).card) (om := d.om j) (by omega)
            omega
end Formalism.MainNotions.LemmaBAlt.B2.Dat
