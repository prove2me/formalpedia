-- Prove2me | solution 1 for GlobalTheory.NL.GradedLat.pow_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:43:35.547297+00:00
-- url     : https://prove2.me/submissions/95ee683d-53e8-42e0-aad1-27f6df1fb655

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Theorems.hex_b5.hex_f7.Thm_GlobalTheory_NL_GradedLat_val_nat_nonneg
import Theorems.hex_13.hex_99.Thm_GlobalTheory_NL_GradedLat_val_int_nonneg
import Theorems.hex_53.hex_e0.Thm_GlobalTheory_NL_GradedLat_val_mul_ge
import Theorems.hex_75.hex_b5.Thm_GlobalTheory_NL_GradedLat_val_mul_ge_left
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_NL_GradedLat_val_mul_ge_right
import Theorems.hex_e5.hex_8d.Thm_GlobalTheory_NL_GradedLat_expand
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℚ))
namespace GlobalTheory.NL.GradedLat
theorem _root_.solution {l : ℕ} (hl : l.Prime) (hv : v (l : L) = 1) {s : ℕ} (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s)
    {u : L} (hu : v (u - 1) = (s : WithTop ℚ)) {n : ℕ} (hn : 0 < n) : u ^ n ≠ 1 := by
  intro hun
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hun⟩
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [sub_self, v.map_zero] at hu
    exact WithTop.natCast_ne_top s hu.symm
  have ho : orderOf u ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd ho
  have hpos : 0 < orderOf u := hfin.orderOf_pos
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp [hm] at hpos)
  have hx1 : u ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm0.ne' (by
    rw [hm]; exact lt_mul_of_one_lt_left hm0 hp.one_lt)
  have hxp : (u ^ m) ^ p = 1 := by rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
  have s1 : (1 : WithTop ℚ) ≤ (s : WithTop ℚ) := by exact_mod_cast hs
  have s0 : (0 : WithTop ℚ) ≤ (s : WithTop ℚ) := le_trans zero_le_one s1
  have hy : (s : WithTop ℚ) ≤ v (u ^ m - 1) := by
    obtain ⟨z, hz0, hz⟩ := expand v (u - 1) (hu ▸ s0) m
    rw [add_sub_cancel] at hz
    rw [hz]
    have h0 : 0 ≤ v (u - 1) := hu ▸ s0
    exact val_mul_ge_left v hu.ge (v.map_le_add (v.map_le_add (val_nat_nonneg v _)
      (val_mul_ge_left v (val_nat_nonneg v _) h0)) (val_mul_ge_left v (val_mul_ge_left v h0 h0) hz0))
  set y := u ^ m - 1 with hydef
  have hy0 : y ≠ 0 := sub_ne_zero.2 hx1
  obtain ⟨z, hz0, hz⟩ := expand v y (s0.trans hy) p
  have : 1 + y = u ^ m := by rw [hydef]; ring
  rw [this, hxp, sub_self] at hz
  have hz' : (p : L) = -((p.choose 2 : ℕ) * y + y * y * z) := by
    have := (mul_eq_zero.1 hz.symm).resolve_left hy0
    linear_combination this
  have y1 : (1 : WithTop ℚ) ≤ v y := s1.trans hy
  have hB : (1 + 1 : WithTop ℚ) ≤ v (y * y * z) := val_mul_ge_left v (val_mul_ge v y1 y1) hz0
  have lt12 : (1 : WithTop ℚ) < 1 + 1 := by
    exact_mod_cast (by norm_num : (1 : ℚ) < 1 + 1)
  by_cases hpl : p = l
  · subst hpl
    have hA : (1 + 1 : WithTop ℚ) ≤ v (((p.choose 2 : ℕ) : L) * y) := by
      by_cases h : p = 2
      · have : (1 + 1 : WithTop ℚ) ≤ (s : WithTop ℚ) := by exact_mod_cast h2 h
        exact val_mul_ge_right v (val_nat_nonneg v _) (this.trans hy)
      · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 2) (by norm_num)
          (lt_of_le_of_ne hp.two_le (Ne.symm h))
        rw [hc, Nat.cast_mul]
        exact val_mul_ge v (val_mul_ge_left v hv.ge (val_nat_nonneg v _)) y1
    have := v.map_le_add hA hB
    rw [← v.map_neg, ← hz', hv] at this
    exact absurd this (not_le.2 lt12)
  · have hA : (1 : WithTop ℚ) ≤ v (((p.choose 2 : ℕ) : L) * y) :=
      val_mul_ge_right v (val_nat_nonneg v _) y1
    have hP := v.map_le_add hA (lt12.le.trans hB)
    rw [← v.map_neg, ← hz'] at hP
    have hcop : IsCoprime (p : ℤ) (l : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hl).2 hpl)
    obtain ⟨a, b, hab⟩ := hcop
    have hab' : (a : L) * p + (b : L) * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) hab
    have := v.map_le_add (val_mul_ge_right v (val_int_nonneg v a) hP)
      (val_mul_ge_right v (val_int_nonneg v b) hv.ge)
    rw [hab', v.map_one] at this
    exact absurd this (not_le.2 zero_lt_one)
end GlobalTheory.NL.GradedLat
