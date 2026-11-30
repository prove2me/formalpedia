-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_PeriodTie_exists_map_g__7cb832919180
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:01:31.303107+00:00
-- url     : https://prove2.me/submissions/7629abe5-1a89-462a-978e-1506ce124f4a

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Theorems.hex_ec.hex_6c.Thm_GlobalTheory_Mem_PeriodTie_exists_action
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_Mem_PeriodTie_quartic_eq_zero
import Theorems.hex_e5.hex_12.Thm_GlobalTheory_Mem_PeriodTie_quartic_discr
import Theorems.hex_53.hex_27.Thm_GlobalTheory_Mem_PeriodTie_quartic_sum
import Theorems.hex_a7.hex_04.Thm_GlobalTheory_Mem_PeriodTie_exists_order_three
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_weierstrassP_eq_iff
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution (L : PeriodPair) (hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 1) {β : ℂ} {d : ℕ} (hd : d % 3 ≠ 0)
    (hβ : β ^ 2 = -d) (hs : ∀ l ∈ L.lattice, β * l ∈ L.lattice) :
    ∃ u : ℂ, u ^ 3 = 1 ∧ ∀ σ : ℂ ≃+* ℂ, σ β = β → σ (L.g₂ ^ 3) = L.g₂ ^ 3 → σ (L.g₃ ^ 2) = L.g₃ ^ 2 →
      σ (u * L.g₂) = u * L.g₂ := by
  have hββ : ∀ t, 3 * t ∈ L.lattice → β * (β * t) - t ∈ L.lattice ∨ β * (β * t) + t ∈ L.lattice := fun t ht => by
    obtain ⟨n, hn | hn⟩ : ∃ n : ℕ, d + 1 = 3 * n ∨ d = 3 * n + 1 := by
      rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with h | h
      · exact ⟨d / 3, .inr (by omega)⟩
      · exact ⟨d / 3 + 1, .inl (by omega)⟩
    · have hn' : (d : ℂ) + 1 = 3 * n := by exact_mod_cast hn
      left
      convert neg_mem (nsmul_mem ht n) using 1
      rw [nsmul_eq_mul]; linear_combination t * hβ - t * hn'
    · have hn' : (d : ℂ) = 3 * n + 1 := by exact_mod_cast hn
      right
      convert neg_mem (nsmul_mem ht n) using 1
      rw [nsmul_eq_mul]; linear_combination t * hβ - t * hn'
  have h3β : ∀ t, 3 * t ∈ L.lattice → 3 * (β * t) ∈ L.lattice := fun t ht => by
    rw [mul_left_comm]; exact hs _ ht
  have hnβ : ∀ t, 3 * t ∈ L.lattice → t ∉ L.lattice → β * t ∉ L.lattice := fun t ht hn h => hn <| by
    rcases hββ t ht with e | e
    · simpa using sub_mem (hs _ h) e
    · simpa using sub_mem e (hs _ h)
  have hA : ∀ t, 3 * t ∈ L.lattice → t ∉ L.lattice → ℘[L] (β * (β * t)) = ℘[L] t := fun t ht hn =>
    (weierstrassP_eq_iff L (hnβ _ (h3β t ht) (hnβ t ht hn)) hn).2 (hββ t ht)
  have hB : ∀ s t, 3 * s ∈ L.lattice → s ∉ L.lattice → 3 * t ∈ L.lattice → t ∉ L.lattice → ℘[L] s = ℘[L] t →
      ℘[L] (β * s) = ℘[L] (β * t) := fun s t s3 sn t3 tn e => by
    rw [weierstrassP_eq_iff L (hnβ s s3 sn) (hnβ t t3 tn), ← mul_sub, ← mul_add]
    exact ((weierstrassP_eq_iff L sn tn).1 e).imp (hs _) (hs _)
  have hs1 : ∀ l ∈ L.lattice, (β - 1) * l ∈ L.lattice := fun l hl => by
    rw [sub_mul, one_mul]; exact sub_mem (hs l hl) hl
  have hs2 : ∀ l ∈ L.lattice, (β + 1) * l ∈ L.lattice := fun l hl => by
    rw [add_mul, one_mul]; exact add_mem (hs l hl) hl
  have hne : ∀ t, 3 * t ∈ L.lattice → (β - 1) * t ∉ L.lattice → (β + 1) * t ∉ L.lattice →
      ℘[L] t ≠ ℘[L] (β * t) := fun t ht a b e => by
    have tn : t ∉ L.lattice := fun h => a (hs1 _ h)
    rcases (weierstrassP_eq_iff L (hnβ t ht tn) tn).1 e.symm with e | e
    · exact a (by convert e using 1; ring)
    · exact b (by convert e using 1; ring)
  obtain ⟨t, t3, ta, tb⟩ := exists_order_three L (Nat.pos_of_ne_zero (by rintro rfl; simp at hd)) hβ hs
  have tn : t ∉ L.lattice := fun h => ta (hs1 _ h)
  have hx := quartic_eq_zero L tn t3
  have hy := quartic_eq_zero L (hnβ t t3 tn) (h3β t t3)
  have hv := quartic_discr hx hy (hne t t3 ta tb)
  rw [hΔ] at hv
  refine ⟨(L.g₂ - 3 * (℘[L] t + ℘[L] (β * t)) ^ 2)⁻¹, by rw [inv_pow, hv, inv_one], fun σ hσ h2 h3 => ?_⟩
  obtain ⟨η, e2, -, h⟩ := exists_action L σ h2 h3
  obtain ⟨t', h⟩ := h t
  have t3' := (h 3 (map_ofNat σ 3) fun l hl => by simpa using nsmul_mem hl 3).1.1 t3
  have ta' := mt (h (β - 1) (by rw [map_sub, map_one, hσ]) hs1).1.2 ta
  have tb' := mt (h (β + 1) (by rw [map_add, map_one, hσ]) hs2).1.2 tb
  have tn' : t' ∉ L.lattice := fun h => ta' (hs1 _ h)
  have fx := (h 1 (map_one σ) fun l hl => by simpa using hl).2 (by simpa using tn)
  rw [one_mul, one_mul] at fx
  have fy := (h β hσ hs).2 (hnβ t t3 tn)
  have hsq : (℘[L] t' + ℘[L] (β * t')) ^ 2 = (℘[L] t + ℘[L] (β * t)) ^ 2 := by
    by_cases c1 : ℘[L] t = ℘[L] t'
    · rw [hB _ _ t3 tn t3' tn' c1, c1]
    by_cases c2 : ℘[L] t = ℘[L] (β * t')
    · rw [hB _ _ t3 tn (h3β _ t3') (hnβ _ t3' tn') c2, hA _ t3' tn', c2, add_comm]
    have c3 : ℘[L] (β * t) ≠ ℘[L] t' := fun e => c2 (by
      rw [← hB _ _ (h3β _ t3) (hnβ _ t3 tn) t3' tn' e, hA _ t3 tn])
    have c4 : ℘[L] (β * t) ≠ ℘[L] (β * t') := fun e => c1 (by
      rw [← hA _ t3 tn, hB _ _ (h3β _ t3) (hnβ _ t3 tn) (h3β _ t3') (hnβ _ t3' tn') e, hA _ t3' tn'])
    rw [quartic_sum hx hy (quartic_eq_zero L tn' t3') (quartic_eq_zero L (hnβ _ t3' tn') (h3β _ t3'))
      (hne t t3 ta tb) c1 c2 c3 c4 (hne t' t3' ta' tb'), neg_sq]
  have hσv : σ (L.g₂ - 3 * (℘[L] t + ℘[L] (β * t)) ^ 2) = η ^ 2 * (L.g₂ - 3 * (℘[L] t + ℘[L] (β * t)) ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_add, map_ofNat, fx, fy, e2, ← hsq]; ring
  generalize L.g₂ - 3 * (℘[L] t + ℘[L] (β * t)) ^ 2 = v at hv hσv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hη : η ^ 2 ≠ 0 := left_ne_zero_of_mul (hσv ▸ (map_ne_zero σ).2 hv0)
  rw [map_mul, map_inv₀, hσv, e2, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hη, one_mul]
end GlobalTheory.Mem.PeriodTie
