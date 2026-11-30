-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.interlacing_signs_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:11.757131+00:00
-- url     : https://prove2.me/submissions/8a15586c-fd93-4c75-bba5-1974692b34e8

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_89.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_interlace_above
import Theorems.hex_29.hex_ce.Thm_Formalism_MainNotions_BesselShellMomentBounds_interlace_below
import Theorems.hex_c6.hex_58.Thm_Formalism_MainNotions_BesselShellMomentBounds_xPoly_ofReal
import Theorems.hex_1b.hex_55.Thm_Formalism_MainNotions_BesselShellMomentBounds_prod_sign_cases
import Theorems.hex_e5.hex_99.Thm_Formalism_MainNotions_BesselShellMomentBounds_cut_sides
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) : Formalism.MainNotions.OnePlaceEstimates.adm3b D := by
  intro k0 u u' T T' I hT hT' hcut hex
  obtain ⟨l, a, b, hne, hab, rfl, hmin, hmax, hdist⟩ := hcut
  have hside : ∀ y ∈ Set.Icc a b, 2 ≤ y + max (u l) (u' l) ∧ y + min (u l) (u' l) ≤ -2 :=
    fun y hy => cut_sides hmin hmax hy (hdist y hy)
  refine ⟨⟨∏ j : Fin k0, (if j.val < l.val then (1 : ℝ) else -1), prod_sign_cases _ _, ?_⟩, ?_⟩
  · intro ρ hρ hρ' Y hY
    obtain ⟨hM, hm⟩ := hside Y hY
    have key : ∀ e : ℝ, |e| ≤ 1 →
        0 < (∏ j : Fin k0, (if j.val < l.val then (1 : ℝ) else -1)) * ∏ j : Fin k0, (Y + e + ρ j) := by
      intro e he
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun j _ => ?_
      obtain ⟨e1, e2⟩ := abs_le.1 he
      by_cases hj : j.val < l.val
      · have h1 := interlace_above hρ l j hj
        have h2 := interlace_above hρ' l j hj
        have h3 : max (u l) (u' l) < ρ j := max_lt h1 h2
        rw [if_pos hj]; linarith
      · have h1 := interlace_below hρ l j (not_lt.1 hj)
        have h2 := interlace_below hρ' l j (not_lt.1 hj)
        have h3 : ρ j < min (u l) (u' l) := lt_min h1 h2
        rw [if_neg hj]; linarith
    refine ⟨?_, ?_, ?_⟩
    · have := key 0 (by simp)
      rw [xPoly_ofReal, Complex.ofReal_re]; simpa using this
    · have := key 1 (by simp)
      rw [show ((Y : ℂ) + 1) = ((Y + 1 : ℝ) : ℂ) by push_cast; ring, xPoly_ofReal, Complex.ofReal_re]; exact this
    · have := key (-1) (by simp)
      rw [show ((Y : ℂ) - 1) = ((Y + -1 : ℝ) : ℂ) by push_cast; ring, xPoly_ofReal, Complex.ofReal_re]; exact this
  · intro Y hY
    obtain ⟨ρ, hρ, hρ'⟩ := hex
    obtain ⟨hM, hm⟩ := hside Y hY
    have hq : qPoly T T' u u' (Y : ℂ) =
        ((-(T * T') * ∏ i : Fin (k0 + 1), ((Y + 1 / 2 + u i) * (Y + 1 / 2 + u' i)) : ℝ) : ℂ) := by
      simp [qPoly]
    rw [hq, Complex.ofReal_re, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hl : (Y + 1 / 2 + u l) * (Y + 1 / 2 + u' l) < 0 := by
      rcases le_total (u l) (u' l) with h | h
      · rw [max_eq_right h] at hM; rw [min_eq_left h] at hm
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · rw [max_eq_left h] at hM; rw [min_eq_right h] at hm
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hrest : 0 < ∏ i ∈ Finset.univ.erase l, ((Y + 1 / 2 + u i) * (Y + 1 / 2 + u' i)) := by
      refine Finset.prod_pos fun i hi => ?_
      have hil : i ≠ l := (Finset.mem_erase.1 hi).1
      rcases lt_or_gt_of_ne (fun h => hil (Fin.ext h) : i.val ≠ l.val) with h | h
      · have hi0 : i.val < k0 := by have := l.isLt; omega
        have e : (⟨i.val, hi0⟩ : Fin k0).castSucc = i := Fin.ext rfl
        have a1 := (hρ ⟨i.val, hi0⟩).1
        have a2 := (hρ' ⟨i.val, hi0⟩).1
        rw [e] at a1 a2
        have b1 := interlace_above hρ l ⟨i.val, hi0⟩ h
        have b2 := interlace_above hρ' l ⟨i.val, hi0⟩ h
        have b3 : max (u l) (u' l) < ρ ⟨i.val, hi0⟩ := max_lt b1 b2
        exact mul_pos (by linarith) (by linarith)
      · have hi0 : i.val - 1 < k0 := by have := i.isLt; omega
        have e : (⟨i.val - 1, hi0⟩ : Fin k0).succ = i := Fin.ext (by simp; omega)
        have a1 := (hρ ⟨i.val - 1, hi0⟩).2
        have a2 := (hρ' ⟨i.val - 1, hi0⟩).2
        rw [e] at a1 a2
        have b1 := interlace_below hρ l ⟨i.val - 1, hi0⟩ (by simp; omega)
        have b2 := interlace_below hρ' l ⟨i.val - 1, hi0⟩ (by simp; omega)
        have b3 : ρ ⟨i.val - 1, hi0⟩ < min (u l) (u' l) := lt_min b1 b2
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hTT : 0 < T * T' := mul_pos hT hT'
    nlinarith [mul_pos hTT (mul_pos (neg_pos.2 hl) hrest)]
end Formalism.MainNotions.BesselShellMomentBounds
