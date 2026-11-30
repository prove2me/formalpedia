-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_Vbound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:30.115968+00:00
-- url     : https://prove2.me/submissions/02f8e1c3-76f1-49ae-bc87-2c62e710e1e0

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_57.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_szf_card_Tau
import Theorems.hex_11.hex_8e.Thm_Formalism_MainNotions_BridgeLemma_product_formula_first
import Theorems.hex_10.hex_de.Thm_Formalism_MainNotions_BridgeLemma_product_formula_second
import Theorems.hex_3e.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_product_formula_third
import Theorems.hex_bb.hex_24.Thm_Formalism_FourierDecayAlt_P_threshold_products
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (u u' : D.what₂.Word) (CA Ct I : ℝ) (K : ℕ)
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hI : 0 < I)
    (hba : ∀ v, (x v).b - (x v).a = I) (hCA : 1 ≤ CA) (hCt : 0 < Ct) (hka : 0 < D.host.ka)
    (hkapi : D.host.ka ≤ Real.pi) (hg1 : 1 ≤ gg D) (hN0 : 0 < NA D) (hCpi : CA * Real.pi * NA D / I ≤ 1)
    (hprod : ∏ τ, tV D u u' τ ≤ Ct)
    (hB : ∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ≤
        1 * tV D u u' τ * Real.sqrt (K : ℝ))
    (hB1 : ∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ≤
        1 * tV D u u' τ * Real.sqrt (K : ℝ) * Real.sqrt (NA D ^ 3 / D.s.Del)) :
    0 < ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ∧
    (ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1) ^ D.R.f * (Real.sqrt ((K : ℝ) * NA D ^ 3 / (D.s.Del : ℝ))) ^ D.R.f ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ (2 * D.R.f) ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ D.R.f ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Real.sqrt Ct * (Real.sqrt (Real.pi * CA * 1 * Real.sqrt (K : ℝ) / Real.sqrt (Tr D u * Tr D u'))) ^ D.R.f) := by
  have hTT : 0 < Tr D u * Tr D u' := mul_pos (Tr_pos D u) (Tr_pos D u')
  have hDel0 : (0 : ℝ) < D.s.Del := by exact_mod_cast D.s.Del_pos
  have ht0 : ∀ τ, 0 ≤ tV D u u' τ := fun τ => Real.sqrt_nonneg _
  have TP := fun (i s : ℕ) (hi : 1 ≤ i) => Formalism.FourierDecayAlt.P.threshold_products D.what₂.Tau (tV D u u')
    (fun τ => gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1))
    (fun τ => gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b))
    K CA 1 Ct D.host.ka (NA D) I (gg D) (D.s.Del : ℝ) (Tr D u * Tr D u') i s
    hCA one_pos hCt hka hkapi hN0 hI hg1 hDel0 hTT hCpi ht0 hprod
    (fun τ => ⟨(hB1 τ).1.le, (hB1 τ).2⟩) (fun τ => ⟨(hB τ).1.le, (hB τ).2⟩) hi
  simp only [szf_card_Tau] at TP
  generalize hM1 : Ct * (CA * 1) ^ D.R.f * (Real.sqrt ((K : ℝ) * NA D ^ 3 / (D.s.Del : ℝ))) ^ D.R.f = M1 at TP ⊢
  generalize hM2 : Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ (2 * D.R.f) = M2 at TP ⊢
  generalize hM3 : Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ D.R.f = M3 at TP ⊢
  generalize hM4 : Real.sqrt Ct *
    (Real.sqrt (Real.pi * CA * 1 * Real.sqrt (K : ℝ) / Real.sqrt (Tr D u * Tr D u'))) ^ D.R.f = M4 at TP ⊢
  have hE1 := product_formula_first D hdd hgn hka CA (NA D) (Tr D u) (Tr D u') I hI x L hL hba
  have hE2 := product_formula_second D hdd hgn hka CA (NA D) (Tr D u) (Tr D u') I hI x L hL hba
  have hE3 := product_formula_third D hdd hgn hka CA (NA D) (Tr D u) (Tr D u') I hI hTT x L hL hba
  have hy1 := hE1 1 le_rfl (by omega)
  simp only [↓reduceIte] at hy1
  unfold ThInvF
  generalize hS : ({y | ∃ i, 1 ≤ i ∧ i ≤ D.R.rS + 1 ∧
          y = (∏ v, xSz D CA CA (NA D) (kaV D (gE D) v) (Tr D u) (Tr D u') (x v) i) / nrmHalf D (L.aaV i 1)} ∪
        {y | ∃ i s, 1 ≤ i ∧ 2 ≤ s ∧ i - 1 + s ≤ D.R.rS + 1 ∧
          y = (∏ v, LamSz D CA CA (NA D) (kaV D (gE D) v) (Tr D u) (Tr D u') (x v) i s) /
            min (nrmHalf D (L.aaV i s)) (nrmHalf D (L.aaP i (s - 1)))} ∪
        {y | ∃ i, 1 ≤ i ∧ i ≤ D.R.rS ∧
          y = (∏ v, LamPSz D CA CA (NA D) (kaV D (gE D) v) (Tr D u) (Tr D u') (x v) i) /
            nrmHalf D (L.aaP i (D.R.rS + 2 - i))} : Set ℝ) = S
  have hall : ∀ y ∈ S, y ≤ max (max M1 M2) (max M3 M4) := by
    rw [← hS]
    rintro y ((⟨i, hi1, hi2, rfl⟩ | ⟨i, s, hi1, hs2, his, rfl⟩) | ⟨i, hi1, hi2, rfl⟩)
    · by_cases h1 : i = 1
      · subst h1
        rw [hy1]
        exact le_trans (TP 1 2 le_rfl).1 (le_trans (le_max_left _ _) (le_max_left _ _))
      · have e := hE1 i hi1 hi2
        simp only [if_neg h1] at e
        rw [e]
        exact le_trans ((TP i 2 hi1).2.1 (by omega)) (le_trans (le_max_right _ _) (le_max_left _ _))
    · rw [hE2 i s hi1 hs2 his]
      exact le_trans ((TP i s hi1).2.2.1 hs2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hE3 i hi1 hi2]
      exact le_trans (TP i 2 hi1).2.2.2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmem : (∏ v, xSz D CA CA (NA D) (kaV D (gE D) v) (Tr D u) (Tr D u') (x v) 1) / nrmHalf D (L.aaV 1 1) ∈ S := by
    rw [← hS]
    exact Or.inl (Or.inl ⟨1, le_rfl, by omega, rfl⟩)
  constructor
  · refine lt_of_lt_of_le ?_ (le_csSup ⟨_, hall⟩ hmem)
    rw [hy1]
    refine Finset.prod_pos (fun v _ => ?_)
    simp only [Sz.xHat, show 2 * 1 - 2 = 0 from rfl, pow_zero, mul_one]
    exact mul_pos (lt_of_lt_of_le one_pos hCA) (hB1 v).1
  · have hVle : sSup S ≤ max (max M1 M2) (max M3 M4) := csSup_le ⟨_, hmem⟩ hall
    rcases le_max_iff.1 hVle with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases le_max_iff.1 h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
end Formalism.MainNotions.BridgeLemma
