-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.recip_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:51:17.107141+00:00
-- url     : https://prove2.me/submissions/3fce5817-9c27-4386-ab8c-3abd14a7aa7f

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Theorems.hex_65.hex_df.Thm_GlobalTheory_TorsionIntegral_sum_prod
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_TorsionIntegral_dbl_recip
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_b2.Thm_GlobalTheory_derivWeierstrassP_eq_zero_iff
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (L : PeriodPair) {z w s1 s2 s4 : ℂ} (h1 : IsRecip L z s1)
    (hw : w ∉ L.lattice) (h2 : L.weierstrassP w * s2 = 1) (h4 : IsRecip L (z - w) s4)
    (hD : (1 + L.g₂ / 4 * s1 * s2) ^ 2 + L.g₃ * s1 * s2 * (s1 + s2) ≠ 0) :
    IsRecip L (z + w) ((2 * (s1 + s2) - L.g₂ / 2 * s1 * s2 * (s1 + s2) - L.g₃ * s1 ^ 2 * s2 ^ 2) /
      ((1 + L.g₂ / 4 * s1 * s2) ^ 2 + L.g₃ * s1 * s2 * (s1 + s2)) - s4) := by
  have hx2 : L.weierstrassP w ≠ 0 := left_ne_zero_of_mul_eq_one h2
  rcases h1 with ⟨hz, rfl⟩ | ⟨hz, h1⟩
  · have a : z + w ∉ L.lattice := fun h => hw (by simpa using sub_mem h hz)
    have b : z - w ∉ L.lattice := fun h => hw (by simpa using sub_mem hz h)
    have c : L.weierstrassP (z + w) = L.weierstrassP w :=
      (GlobalTheory.weierstrassP_eq_iff L a hw).2 (Or.inl (by simpa using hz))
    have d : L.weierstrassP (z - w) = L.weierstrassP w :=
      (GlobalTheory.weierstrassP_eq_iff L b hw).2 (Or.inr (by simpa using hz))
    rcases h4 with h4 | h4
    · exact absurd h4.1 b
    · refine Or.inr ⟨a, ?_⟩
      rw [d] at h4
      rw [c]
      simp only [mul_zero, zero_mul, add_zero, zero_add, one_pow, div_one, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linear_combination 2 * h2 - h4.2
  have hx1 : L.weierstrassP z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  by_cases hne : L.weierstrassP z = L.weierstrassP w
  · have hs : s1 = s2 := by
      rw [hne] at h1; exact mul_left_cancel₀ hx2 (h1.trans h2.symm)
    subst hs
    by_cases hm : z - w ∈ L.lattice
    · have h40 : s4 = 0 := by
        rcases h4 with h4 | h4
        · exact h4.2
        · exact absurd hm h4.1
      subst h40
      by_cases hww : w + w ∈ L.lattice
      · refine Or.inl ⟨by simpa [sub_add_add_cancel, add_assoc] using add_mem hm hww, ?_⟩
        have hy := (GlobalTheory.derivWeierstrassP_eq_zero_iff L hw).2 hww
        have hsq := L.derivWeierstrassP_sq w hw
        rw [hy] at hsq
        rw [sub_zero, div_eq_zero_iff]
        left
        obtain rfl : s1 = (L.weierstrassP w)⁻¹ := eq_inv_of_mul_eq_one_right h2
        field_simp
        linear_combination -2 * hsq
      · have a : z + w ∉ L.lattice := fun h => hww (by
          have := sub_mem h hm
          rwa [show z + w - (z - w) = w + w by ring] at this)
        have c : L.weierstrassP (z + w) = L.weierstrassP (w + w) :=
          (GlobalTheory.weierstrassP_eq_iff L a hww).2 (Or.inl (by simpa using hm))
        refine Or.inr ⟨a, ?_⟩
        rw [c, sub_zero, ← mul_div_assoc, dbl_recip L hw h2 hww, div_self hD]
    · have hp : z + w ∈ L.lattice := ((GlobalTheory.weierstrassP_eq_iff L hz hw).1 hne).resolve_left hm
      have hww : w + w ∉ L.lattice := fun h => hm (by
          have := sub_mem hp h
          rwa [show z + w - (w + w) = z - w by ring] at this)
      have c : L.weierstrassP (z - w) = L.weierstrassP (w + w) :=
        (GlobalTheory.weierstrassP_eq_iff L hm hww).2 (Or.inr (by
          rwa [show z - w + (w + w) = z + w by ring]))
      have h4' := (h4.resolve_left (fun h => hm h.1)).2
      rw [c] at h4'
      refine Or.inl ⟨hp, ?_⟩
      rw [sub_eq_zero, div_eq_iff hD, ← dbl_recip L hw h2 hww]
      linear_combination (-(2 * (s1 + s1) - L.g₂ / 2 * s1 * s1 * (s1 + s1) - L.g₃ * s1 ^ 2 * s1 ^ 2)) * h4'
  · have hn := mt (GlobalTheory.weierstrassP_eq_iff L hz hw).2 hne
    rw [not_or] at hn
    have h4' := (h4.resolve_left (fun h => hn.1 h.1)).2
    obtain ⟨hs, hp⟩ := sum_prod L hz hw hne
    refine Or.inr ⟨hn.2, ?_⟩
    generalize L.weierstrassP (z + w) = x3 at *
    generalize L.weierstrassP (z - w) = x4 at *
    generalize L.weierstrassP z = x1 at *
    generalize L.weierstrassP w = x2 at *
    have eN : 2 * (s1 + s2) - L.g₂ / 2 * s1 * s2 * (s1 + s2) - L.g₃ * s1 ^ 2 * s2 ^ 2 =
        (x3 + x4) * ((x1 - x2) ^ 2 * s1 ^ 2 * s2 ^ 2) := by
      obtain rfl : s1 = x1⁻¹ := eq_inv_of_mul_eq_one_right h1
      obtain rfl : s2 = x2⁻¹ := eq_inv_of_mul_eq_one_right h2
      field_simp
      linear_combination -2 * hs
    have eD : (1 + L.g₂ / 4 * s1 * s2) ^ 2 + L.g₃ * s1 * s2 * (s1 + s2) =
        (x3 * x4) * ((x1 - x2) ^ 2 * s1 ^ 2 * s2 ^ 2) := by
      obtain rfl : s1 = x1⁻¹ := eq_inv_of_mul_eq_one_right h1
      obtain rfl : s2 = x2⁻¹ := eq_inv_of_mul_eq_one_right h2
      field_simp
      linear_combination -16 * hp
    rw [eD] at hD
    rw [eN, eD, mul_div_mul_right _ _ (right_ne_zero_of_mul hD)]
    have h34 := left_ne_zero_of_mul hD
    have hx3 := left_ne_zero_of_mul h34
    have hx4 := right_ne_zero_of_mul h34
    obtain rfl : s4 = x4⁻¹ := eq_inv_of_mul_eq_one_right h4'
    field_simp
    ring
end GlobalTheory.TorsionIntegral
