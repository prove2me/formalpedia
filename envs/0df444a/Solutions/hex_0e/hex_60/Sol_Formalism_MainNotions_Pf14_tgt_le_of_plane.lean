-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.tgt_le_of_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:00.453024+00:00
-- url     : https://prove2.me/submissions/19298aba-aa31-4954-a444-747e099698c8

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_f0.hex_c2.Thm_Formalism_MainNotions_Pf14_colSpan_mul_le
import Theorems.hex_d4.hex_8b.Thm_Formalism_MainNotions_Pf14_Ng_unit
import Theorems.hex_00.hex_2a.Thm_Formalism_MainNotions_Pf14_mem_plane
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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


section
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
section Col
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
end Col
section Witt
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
private theorem dvd_of_cc_lemma_4 (x : WF p n') (hx : WittVector.constantCoeff x = 0) :
    ∃ w : WF p n', x = (p : WF p n') * w := by
  by_cases h0 : x = 0
  · exact ⟨0, by rw [h0, mul_zero]⟩
  obtain ⟨m, b, hb, hxb⟩ := WittVector.exists_eq_pow_p_mul x h0
  cases m with
  | zero =>
    exfalso
    rw [pow_zero, one_mul] at hxb
    rw [hxb, WittVector.constantCoeff_apply] at hx
    exact hb hx
  | succ m =>
    exact ⟨(p : WF p n') ^ m * b, by rw [hxb, pow_succ', mul_assoc]⟩
private theorem cc_zero_lemma_3 (r : ℕ) (g g' : Matrix (Fin k) (Fin k) (WF p n')) (hg' : IsGLW g')
    (hpl : ratPlane p n' r g ≤ ratPlane p n' r g') (c i : Fin k) (hc : c.val < r) (hi : ¬ i.val < r) :
    WittVector.constantCoeff ((g⁻¹ * g') c i) = 0 := by
  have hmem : (fun j => WittVector.constantCoeff (g⁻¹ c j)) ∈ ratPlane p n' r g' := by
    apply hpl
    apply Submodule.subset_span
    exact ⟨c, hc, rfl⟩
  obtain ⟨a, ha⟩ := (mem_plane r g' _).mp hmem
  have hrow : ∀ j, WittVector.constantCoeff (g⁻¹ c j) =
      ∑ l, a l * (if l.val < r then WittVector.constantCoeff (g'⁻¹ l j) else 0) := by
    intro j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply] using
      congrFun ha j
  have hone : ∀ l : Fin k, l.val < r →
      ∑ j, WittVector.constantCoeff (g'⁻¹ l j) * WittVector.constantCoeff (g' j i) = 0 := by
    intro l hl
    have h1 : (g'⁻¹ * g') l i = 0 := by
      rw [Matrix.nonsing_inv_mul _ hg', Matrix.one_apply_ne]
      intro hli
      exact hi (hli ▸ hl)
    have h2 := congrArg WittVector.constantCoeff h1
    rw [Matrix.mul_apply, map_sum] at h2
    simpa [map_mul] using h2
  rw [Matrix.mul_apply, map_sum]
  simp only [map_mul, hrow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  by_cases hl : l.val < r
  · simp only [hl, if_true, mul_assoc, ← Finset.mul_sum, hone l hl, mul_zero]
  · simp [hl]
end Witt
end Formalism.MainNotions.Pf14
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (φ : WF p n' ≃+* W) (r : ℕ) (hpQ : (p : Qq) ≠ 0)
    (g g' : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g) (hg' : IsGLW g')
    (h : Matrix (Fin k) (Fin k) Qq) (hpl : ratPlane p n' r g ≤ ratPlane p n' r g') :
    colSpan W (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k) ≤
      colSpan W (h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r k) := by
  have hZ : ∀ i c : Fin k, ¬ i.val < r → c.val < r →
      ∃ w : W, (Ngi φ g' * Ng φ g) i c = (p : W) * w := by
    intro i c hi hc
    obtain ⟨w, hw⟩ := dvd_of_cc_lemma_4 _ (cc_zero_lemma_3 r g g' hg' hpl c i hc hi)
    refine ⟨φ w, ?_⟩
    have hZe : (Ngi φ g' * Ng φ g) i c = φ ((g⁻¹ * g') c i) := by
      simp only [Matrix.mul_apply, Ngi, Ng, map_sum, map_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [hZe, hw, map_mul, map_natCast]
  have hd : ∀ i c : Fin k, ∃ y : W, algebraMap W Qq ((Ngi φ g' * Ng φ g) i c) *
      (if c.val < r then ((p : Qq))⁻¹ else 1) =
        (if i.val < r then ((p : Qq))⁻¹ else 1) * algebraMap W Qq y := by
    intro i c
    by_cases hi : i.val < r
    · by_cases hc : c.val < r
      · exact ⟨(Ngi φ g' * Ng φ g) i c, by rw [if_pos hi, if_pos hc, mul_comm]⟩
      · refine ⟨(p : W) * (Ngi φ g' * Ng φ g) i c, ?_⟩
        rw [if_pos hi, if_neg hc, mul_one, map_mul, map_natCast, ← mul_assoc,
          inv_mul_cancel₀ hpQ, one_mul]
    · by_cases hc : c.val < r
      · obtain ⟨w, hw⟩ := hZ i c hi hc
        refine ⟨w, ?_⟩
        rw [if_neg hi, if_pos hc, one_mul, hw, map_mul, map_natCast, mul_comm, ← mul_assoc,
          inv_mul_cancel₀ hpQ, one_mul]
      · exact ⟨(Ngi φ g' * Ng φ g) i c, by rw [if_neg hi, if_neg hc, mul_one, one_mul]⟩
  choose Y hY using hd
  have hE : (Ngi φ g' * Ng φ g).map (algebraMap W Qq) * dD Qq p r k =
      dD Qq p r k * Matrix.map Y (algebraMap W Qq) := by
    ext i c
    unfold dD
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    exact hY i c
  have hinv : (Ng φ g').map (algebraMap W Qq) * (Ngi φ g').map (algebraMap W Qq) = 1 := by
    rw [← Matrix.map_mul, Ng_unit φ g' hg']
    simp
  have hM : h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r k =
      h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r k * Matrix.map Y (algebraMap W Qq) := by
    rw [Matrix.mul_assoc (h * (Ng φ g').map (algebraMap W Qq)) (dD Qq p r k), ← hE, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((Ng φ g').map (algebraMap W Qq)), hinv, Matrix.one_mul]
  rw [hM]
  exact colSpan_mul_le _ Y
end Formalism.MainNotions.Pf14
