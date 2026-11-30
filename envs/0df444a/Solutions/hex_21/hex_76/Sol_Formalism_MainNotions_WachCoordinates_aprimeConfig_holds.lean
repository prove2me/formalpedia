-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.aprimeConfig_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:57.276502+00:00
-- url     : https://prove2.me/submissions/85037ea5-da2f-42c9-aeef-0b4cdbab6800

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_fd.hex_71.Thm_Formalism_MainNotions_WachCoordinates_cast_sup_le
import Theorems.hex_3c.hex_5c.Thm_Formalism_MainNotions_WachCoordinates_rF_le
import Theorems.hex_0c.hex_97.Thm_Formalism_MainNotions_WachCoordinates_sigPar_eq
import Theorems.hex_45.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_gPar_A
import Theorems.hex_bd.hex_59.Thm_Formalism_MainNotions_WachCoordinates_hCor_pos
import Theorems.hex_7a.hex_54.Thm_Formalism_MainNotions_WachCoordinates_hCor_neg
import Theorems.hex_72.hex_4b.Thm_Formalism_MainNotions_WachCoordinates_tyA_thick
import Theorems.hex_2f.hex_07.Thm_Formalism_MainNotions_WachCoordinates_tyA_thin
import Theorems.hex_dc.hex_66.Thm_Formalism_MainNotions_WachCoordinates_tyA_size
import Theorems.hex_46.hex_83.Thm_Formalism_MainNotions_WachCoordinates_clusters_sep
import Theorems.hex_92.hex_39.Thm_Formalism_ExponentWindows_exists_cuts_exponent_bounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_23.hex_d8.Thm_Formalism_MainNotions_LocalTheoryWindows_clusters_sep
import Theorems.hex_e5.hex_69.Thm_Formalism_MainNotions_LocalTheoryWindows_tyA_thick
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧ AprimeConfig C := by
  obtain ⟨C₀, hC₀, hcore⟩ := Formalism.ExponentWindows.exists_cuts_exponent_bounds
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro l hl n _ j b w S η typ sz hj hn hthick hCb hclus
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hGpos : (0 : ℝ) ≤ ((w + S + η : ℕ) : ℝ) + 1 := by positivity
  have hCb0 : C₀ * ((j : ℝ) + 1) * (((w + S + η : ℕ) : ℝ) + 1) ≤ b := by
    refine le_trans ?_ hCb
    apply mul_le_mul_of_nonneg_right _ hGpos
    apply mul_le_mul_of_nonneg_right (le_max_left _ _)
    linarith
  have hb2R : (2 : ℝ) * (((w + S + η : ℕ) : ℝ) + 1) ≤ b := by
    refine le_trans ?_ hCb
    apply mul_le_mul_of_nonneg_right _ hGpos
    have h1 : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
    nlinarith
  have hb2 : 2 * (w + S + η + 1) ≤ b := by exact_mod_cast hb2R
  obtain ⟨cuts, ell, hne, hc⟩ := hcore l hl n j sz b w S η
    (20 * (((w + S + η : ℕ) : ℝ) / l + ((b + η + S : ℕ) : ℝ) / ((l : ℝ) - 1) ^ (j + 1) +
        Real.logb l (b + η + S : ℕ) + 1)) hj hn hthick hCb0 (clusters_sep hclus) le_rfl
  have hg : gPar (w + S + η) S η = max (w + S + η) 1 := gPar_A w S η
  have hhA : ∀ i, (b ≤ sz i ∧ sz i ≤ b + η) → hA b w S η sz = b + η + S := by
    intro i hi
    unfold hA; rw [hCor_pos ⟨i, hi⟩]; omega
  have hell : ellMax cuts ell ≤ 3 * j + 1 := Finset.sup_le fun c hc' => (hc c hc').2.2.1
  refine ⟨cuts, ell, ?_, ?_, ?_, ?_, hell, ?_⟩
  · rw [hg]
    by_cases hex : ∃ i, b ≤ sz i ∧ sz i ≤ b + η
    · obtain ⟨i, hi⟩ := hex
      rw [hhA i hi]; omega
    · unfold hA; rw [hCor_neg hex]
  · intro i
    by_cases ht : b ≤ sz i ∧ sz i ≤ b + η
    · left
      rw [hg, hhA i ht]
      unfold tyA
      rw [if_pos ht]
      generalize typ i = t
      cases t <;> simp only [Bool.false_eq_true, if_false, if_true, LT.ok, LT.size] <;> omega
    · right
      exact tyA_thin ht
  · refine ⟨hne, hj, ?_, fun c hc' => (hc c hc').2.1, ?_⟩
    · intro c hc'
      obtain ⟨-, hjl, -, hmem, hno, -⟩ := hc c hc'
      refine ⟨le_trans hj hjl, ?_, hmem, hno⟩
      by_contra hlt
      have h0 := hno n (Nat.pos_of_ne_zero (NeZero.ne n)) (by omega)
      rw [ZMod.natCast_self, sub_zero] at h0
      exact h0 hc'
    · intro c hc' k hk1 hkj
      exact tyA_thin ((hc c hc').1 k hk1 hkj)
  · intro c hc'
    have hcard := (hc c hc').2.2.2.2.2.1
    have heq : thickLv (tyA b η typ sz) ell c = (Finset.range (ell c)).filter
        (fun k : ℕ => b ≤ sz (c - (k : ZMod n)) ∧ sz (c - (k : ZMod n)) ≤ b + η) :=
      Finset.filter_congr fun s _ => tyA_thick b η typ sz _
    unfold ro
    rw [heq]
    exact hcard
  · intro H₁ H₂ hH hHG c hc' s₀ s₁ hs01 hs1 b₀ b₁
    obtain ⟨-, -, -, -, -, -, -, hword⟩ := hc c hc'
    have key : ∀ x y : ℕ,
        (tyA b η typ sz (c - (s₁ : ZMod n)) = LT.up x ∨ tyA b η typ sz (c - (s₁ : ZMod n)) = LT.down x) →
        (tyA b η typ sz (c - (s₀ : ZMod n)) = LT.up y ∨ tyA b η typ sz (c - (s₀ : ZMod n)) = LT.down y) →
        y < l * x ∧ 2 * y ≤ l * x ∧
          2 * initialExponentBound l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts ell < x := by
      intro x y hx hy
      obtain ⟨ht1, rfl⟩ := tyA_size hx
      obtain ⟨ht0, rfl⟩ := tyA_size hy
      obtain ⟨w1, w2, w3⟩ := hword s₁ s₀ hs1 hs01 ht1 ht0
      refine ⟨by exact_mod_cast w1, ?_, ?_⟩
      · have : (2 : ℝ) * sz (c - (s₀ : ZMod n)) ≤ l * sz (c - (s₁ : ZMod n)) := by linarith
        exact_mod_cast this
      · have hl3 : 3 ≤ l := by omega
        have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl3
        have hh := hhA _ ht1
        have hh1 : 1 ≤ b + η + S := by omega
        have hrr : ((rrPar l n H₁ H₂ cuts : ℕ) : ℝ) ≤
            20 * (((w + S + η : ℕ) : ℝ) / l + ((b + η + S : ℕ) : ℝ) / ((l : ℝ) - 1) ^ (j + 1) +
              Real.logb l (b + η + S : ℕ) + 1) := by
          unfold rrPar
          apply cast_sup_le
          · have h1 : 0 ≤ ((b + η + S : ℕ) : ℝ) / ((l : ℝ) - 1) ^ (j + 1) := by
              apply div_nonneg (by positivity); apply pow_nonneg; linarith
            have h2 : 0 ≤ Real.logb l ((b + η + S : ℕ) : ℝ) := by
              apply Real.logb_nonneg (by linarith)
              exact_mod_cast hh1
            positivity
          · intro c₁ hc₁
            rw [Nat.cast_max]
            apply max_le
            · exact rF_le l hl3 n H₁ (w + S + η) (b + η + S) j c₁ hh1
                (fun x => hh ▸ (hH x).1)
                (fun k h1 h2 => (hHG _ ((hc c₁ hc₁).1 k h1 h2)).1)
            · exact rF_le l hl3 n H₂ (w + S + η) (b + η + S) j c₁ hh1
                (fun x => hh ▸ (hH x).2)
                (fun k h1 h2 => (hHG _ ((hc c₁ hc₁).1 k h1 h2)).2)
        have hellR : ((ellMax cuts ell : ℕ) : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hell
        have ha : ((initialExponentBound l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts ell : ℕ) : ℝ) ≤
            Formalism.TruncatedSeriesCounting.WachCoordinates.a0E l (max (w + S + η) 1) (b + η + S) j (3 * j + 1)
              (20 * (((w + S + η : ℕ) : ℝ) / l +
                ((b + η + S : ℕ) : ℝ) / ((l : ℝ) - 1) ^ (j + 1) +
                Real.logb l (b + η + S : ℕ) + 1)) := by
          unfold initialExponentBound Formalism.TruncatedSeriesCounting.WachCoordinates.a0E
          rw [hg, hh, sigPar_eq]
          push_cast at hellR hrr ⊢
          have hgn : (0 : ℝ) ≤ 2 * max ((w : ℝ) + S + η) 1 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hellR hgn]
        have : (2 : ℝ) * (initialExponentBound l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts ell : ℕ) <
            sz (c - (s₁ : ZMod n)) := by linarith
        exact_mod_cast this
    refine ⟨fun h1 h0 => (key b₁ b₀ (Or.inr h1) (Or.inl h0)).1, fun h1 h0 => ?_⟩
    exact (key b₁ b₀ (Or.inl h1) (Or.inr h0)).2
end Formalism.MainNotions.WachCoordinates
