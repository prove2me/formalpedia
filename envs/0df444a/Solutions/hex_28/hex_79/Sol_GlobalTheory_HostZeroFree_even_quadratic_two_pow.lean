-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.even_quadratic_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:02.766426+00:00
-- url     : https://prove2.me/submissions/2ed2c739-983d-4b0c-aae2-7e7d27430df9

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_af.hex_0e.Thm_GlobalTheory_HostZeroFree_exists_sq_two_pow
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution (e : ℕ) (ξ : DirichletCharacter ℂ (4 * 2 ^ e)) (hev : ξ.Even)
    (h2 : ξ ^ 2 = 1) :
    (∀ a : ℕ, Odd a → ξ (a : ZMod (4 * 2 ^ e)) = 1) ∨
    (∀ a : ℕ, Odd a → ξ (a : ZMod (4 * 2 ^ e)) = ((ZMod.χ₈ (a : ZMod 8) : ℤ) : ℂ)) := by
  have hsq : ∀ b : ℤ, Odd b → ξ (b : ZMod (4 * 2 ^ e)) ^ 2 = 1 := by
    intro b hb
    have hu : IsUnit (b : ZMod (4 * 2 ^ e)) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime]
      have : IsCoprime (2 : ℤ) b := by
        obtain ⟨c, rfl⟩ := hb
        exact ⟨-c, 1, by ring⟩
      have h := this.pow_left (m := e + 2)
      convert h using 1
      push_cast; ring
    rw [← MulChar.pow_apply' _ (by norm_num), h2, MulChar.one_apply hu]
  have h1 : ∀ a : ℤ, a % 8 = 1 → ξ (a : ZMod (4 * 2 ^ e)) = 1 := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := exists_sq_two_pow a ha e
    have : (a : ZMod (4 * 2 ^ e)) = (b : ZMod (4 * 2 ^ e)) ^ 2 := by
      rw [← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine Dvd.dvd.trans ⟨2, ?_⟩ hd
      push_cast; ring
    rw [this, map_pow, hsq b hb]
  have hneg : ∀ a : ℤ, ξ ((-a : ℤ) : ZMod (4 * 2 ^ e)) = ξ (a : ZMod (4 * 2 ^ e)) := by
    intro a
    rw [Int.cast_neg, hev.eval_neg]
  have h7 : ∀ a : ℤ, a % 8 = 7 → ξ (a : ZMod (4 * 2 ^ e)) = 1 := by
    intro a ha
    rw [← hneg]; exact h1 _ (by omega)
  have s5 := hsq 5 (by decide)
  have h5 : ∀ a : ℤ, a % 8 = 5 → ξ (a : ZMod (4 * 2 ^ e)) = ξ ((5 : ℤ) : ZMod (4 * 2 ^ e)) := by
    intro a ha
    have := h1 (a * 5) (by omega)
    rw [Int.cast_mul, map_mul] at this
    linear_combination (-ξ (a : ZMod (4 * 2 ^ e))) * s5 + ξ ((5 : ℤ) : ZMod (4 * 2 ^ e)) * this
  have h3 : ∀ a : ℤ, a % 8 = 3 → ξ (a : ZMod (4 * 2 ^ e)) = ξ ((5 : ℤ) : ZMod (4 * 2 ^ e)) := by
    intro a ha
    rw [← hneg]; exact h5 _ (by omega)
  rcases mul_self_eq_one_iff.mp ((sq _).symm.trans s5) with h | h
  · left
    intro a ha
    obtain ⟨c, hc⟩ := ha
    rw [← Int.cast_natCast]
    have : (a : ℤ) % 8 = 1 ∨ (a : ℤ) % 8 = 3 ∨ (a : ℤ) % 8 = 5 ∨ (a : ℤ) % 8 = 7 := by omega
    rcases this with h' | h' | h' | h'
    · exact h1 _ h'
    · rw [h3 _ h', h]
    · rw [h5 _ h', h]
    · exact h7 _ h'
  · right
    intro a ha
    obtain ⟨c, hc⟩ := ha
    rw [← Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
    have : (a : ℤ) % 8 = 1 ∨ (a : ℤ) % 8 = 3 ∨ (a : ℤ) % 8 = 5 ∨ (a : ℤ) % 8 = 7 := by omega
    rcases this with h' | h' | h' | h'
    · rw [h1 _ h', if_pos (by omega)]; simp
    · rw [h3 _ h', h, if_neg (by omega)]; simp
    · rw [h5 _ h', h, if_neg (by omega)]; simp
    · rw [h7 _ h', if_pos (by omega)]; simp
end GlobalTheory.HostZeroFree
