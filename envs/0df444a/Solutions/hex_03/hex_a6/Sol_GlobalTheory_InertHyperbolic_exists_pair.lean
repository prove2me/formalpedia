-- Prove2me | solution 1 for GlobalTheory.InertHyperbolic.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:30:01.772794+00:00
-- url     : https://prove2.me/submissions/e267e045-6504-484f-8451-570a1d9ccd4c

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Theorems.hex_3a.hex_5f.Thm_GlobalTheory_InertHyperbolic_mm_or
import Theorems.hex_48.hex_27.Thm_GlobalTheory_InertHyperbolic_not_mm_one
import Theorems.hex_31.hex_d8.Thm_GlobalTheory_InertHyperbolic_exists_norm_congr
import Theorems.hex_69.hex_1b.Thm_GlobalTheory_InertHyperbolic_exists_odd_pow
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_InertHyperbolic_ge_inv
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.InertHyperbolic
theorem _root_.solution [IsAlgClosed C] (h2 : V.l ≠ 2) (O : Type) [CommRing O] [StarRing O]
    (em : ZMod 2 → (O →+* C)) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) (hsep : ∃ x, V.v (em 0 x - em 1 x) = 0)
    (hst : ∀ a x, em a (star x) = em (a + 1) x) :
    ∃ z : ZMod 2 → C, (∀ a, z (a + 1) * z a = -1) ∧ (∀ a, V.Ge 0 (z a)) ∧
      ∀ N : ℕ, ∃ y : O, ∀ a, V.Ge N (z a - em a y) := by
  obtain ⟨x, hx⟩ := hsep
  have e11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  set t := em 0 x - em 1 x with htdef
  have d0 : em 0 (x - star x) = t := by rw [map_sub, hst, zero_add]
  have d1 : em 1 (x - star x) = -t := by rw [map_sub, hst, e11, htdef]; ring
  have htl : V.MM (t ^ V.l + t) := by
    have := hfr 0 (x - star x)
    rw [zero_add, d0, d1] at this
    unfold VF.MM at this ⊢
    rw [← V.v.map_neg]
    convert this using 2; ring
  obtain ⟨a, b, hab⟩ := exists_norm_congr h2 t hx htl
  set w : O := a + b * (x - star x) with hw
  have w0 : em 0 w = a + b * t := by rw [hw, map_add, map_mul, d0]; simp
  have w1 : em 1 w = a - b * t := by rw [hw, map_add, map_mul, d1]; simp [sub_eq_add_neg]
  set u : C := -((a : C) ^ 2 - (b : C) ^ 2 * t ^ 2) with hu
  have hwu : ∀ c, em (c + 1) w * em c w = -u := by
    intro c
    rcases hcases c with rfl | rfl
    · rw [zero_add, w0, w1, hu]; ring
    · rw [e11, w0, w1, hu]; ring
  obtain ⟨s, hsu, hs1⟩ : ∃ s : C, s ^ 2 = u ∧ V.MM (s - 1) := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) two_pos
    have : V.MM ((s - 1) * (-s - 1)) := by
      convert hab using 1
      linear_combination -hs - hu
    rcases mm_or this with h | h
    · exact ⟨s, hs, h⟩
    · exact ⟨-s, by rw [neg_sq, hs], h⟩
  have hns : ¬ V.MM s := by
    intro h
    apply not_mm_one (V := V)
    have := V.v.map_lt_add h (show 0 < V.v (-(s - 1)) by rw [V.v.map_neg]; exact hs1)
    simpa [VF.MM] using this
  have hs0 : s ≠ 0 := by rintro rfl; exact hns (by simp [VF.MM])
  refine ⟨fun c => em c w * s⁻¹, fun c => ?_, fun c => VF.Ge.mul_int (hint c w) (ge_inv hns), fun N => ?_⟩
  · have := hwu c
    field_simp
    linear_combination this + hsu
  · obtain ⟨m, hm⟩ := exists_odd_pow h2 hs1 N
    refine ⟨w * (-(star w * w)) ^ m, fun c => ?_⟩
    have : em c w * s⁻¹ - em c (w * (-(star w * w)) ^ m) = -(em c w * s⁻¹ * (s ^ (2 * m + 1) - 1)) := by
      rw [map_mul, map_pow, map_neg, map_mul, hst, hwu, neg_neg, ← hsu, ← pow_mul]
      field_simp
      ring
    simp only
    rw [this]
    exact (VF.Ge.mul_int (VF.Ge.mul_int (hint c w) (ge_inv hns)) hm).neg
end GlobalTheory.InertHyperbolic
