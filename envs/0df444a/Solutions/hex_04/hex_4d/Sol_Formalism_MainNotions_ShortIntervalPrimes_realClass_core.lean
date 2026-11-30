-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.realClass_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:02.305901+00:00
-- url     : https://prove2.me/submissions/8f8a9be5-23ca-4c28-98f8-dd1910fe311e

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_d4.hex_72.Thm_Formalism_MainNotions_ShortIntervalPrimes_even_char_two_pow
import Theorems.hex_9b.hex_75.Thm_P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec
import Theorems.hex_de.hex_4c.Thm_Formalism_MainNotions_ShortIntervalPrimes_chi_eight_odd_eq_zmod
import Theorems.hex_2c.hex_35.Thm_Formalism_MainNotions_ShortIntervalPrimes_principal_quartic_character_sq_eq_one
import Theorems.hex_59.hex_c3.Thm_Formalism_MainNotions_ShortIntervalPrimes_real_unit_sq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (e : ℕ) (he : 1 ≤ e) {q d : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (hd : d.Prime)
    (hd4 : d % 4 = 3) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) (hreal : IsRealChar χ)
    (i : Fin 4) (ξ : DirichletCharacter ℂ (2 ^ (e + 2))) (hev : ξ.Even)
    (hv : ∀ a : ℕ, a.Coprime (2 ^ (e + 2) * q * d) → χ (a : ZMod N) = chi0 q d i a * ξ (a : ZMod (2 ^ (e + 2)))) :
    N ≤ 8 ∨ Induces χ (psDir q) (8 * q * d) ∨ Induces χ (fun a => chi8 a * psDir q a) (8 * q * d) ∨
    Induces χ (chDir d) (8 * q * d) ∨ Induces χ (fun a => chi8 a * chDir d a) (8 * q * d) ∨
    Induces χ (fun a => chDir d a * psDir q a) (8 * q * d) ∨
    Induces χ (fun a => chi8 a * chDir d a * psDir q a) (8 * q * d) := by
  have hqp := hq.pos
  have hdp := hd.pos
  have hMpos : 0 < 2 ^ (e + 2) * q * d := by positivity
  have h8pos : 8 * q * d ≠ 0 := by positivity
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : NeZero (2 ^ (e + 2)) := ⟨by positivity⟩

  have hs : ξ ((5 : ℕ) : ZMod (2 ^ (e + 2))) = 1 ∨ ξ ((5 : ℕ) : ZMod (2 ^ (e + 2))) = -1 := by
    have hu5 : IsUnit (((5 : ℕ) : ZMod (2 ^ (e + 2)))) :=
      (ZMod.isUnit_iff_coprime 5 _).2 (Nat.Coprime.pow_right _ (by norm_num))
    obtain ⟨p, hpgt, hpp, hpu⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu5 (2 ^ (e + 2) * q * d + N)
    have cM : p.Coprime (2 ^ (e + 2) * q * d) :=
      (Nat.Prime.coprime_iff_not_dvd hpp).2 (Nat.not_dvd_of_pos_of_lt hMpos (by omega))
    have cN : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hpp).2 (Nat.not_dvd_of_pos_of_lt hNpos (by omega))
    have cq : p.Coprime q := Nat.Coprime.coprime_dvd_right ⟨2 ^ (e + 2) * d, by ring⟩ cM
    have cd : p.Coprime d := Nat.Coprime.coprime_dvd_right ⟨2 ^ (e + 2) * q, by ring⟩ cM
    have h1 := real_unit_sq χ hreal p cN
    have h2 := principal_quartic_character_sq_eq_one q d hq4 hd4 i p cq cd hpp.ne_zero
    rw [hv p cM, mul_pow, h2, one_mul, hpu] at h1
    have h3 : (ξ ((5 : ℕ) : ZMod (2 ^ (e + 2))) - 1) * (ξ ((5 : ℕ) : ZMod (2 ^ (e + 2))) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 h3 with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hcop : ∀ a : ℕ, a.Coprime (8 * q * d) → Odd a ∧ a.Coprime (2 ^ (e + 2) * q * d) := by
    intro a ha
    have c2 : a.Coprime 2 := Nat.Coprime.coprime_dvd_right ⟨4 * q * d, by ring⟩ ha
    have cq : a.Coprime q := Nat.Coprime.coprime_dvd_right ⟨8 * d, by ring⟩ ha
    have cd : a.Coprime d := Nat.Coprime.coprime_dvd_right ⟨8 * q, by ring⟩ ha
    exact ⟨Nat.coprime_two_right.1 c2, Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ c2) cq) cd⟩
  rcases hs with hs | hs
  · have key : ∀ a : ℕ, a.Coprime (8 * q * d) → χ (a : ZMod N) = chi0 q d i a := by
      intro a ha
      obtain ⟨ho, hc⟩ := hcop a ha
      obtain ⟨k, hk, -⟩ := even_char_two_pow e he ξ hev a ho
      rw [hv a hc, hk, hs, one_pow, mul_one]
    fin_cases i
    · left
      have := level_dvd_of_agree' h8pos one_ne_zero χ hp (1 : DirichletCharacter ℂ 1) (fun a ha => by
        rw [key a ha, MulChar.one_apply (isUnit_of_subsingleton _)]; rfl)
      have := Nat.le_of_dvd one_pos this
      omega
    · right; right; right; left
      exact ⟨hp, fun a ha => key a ha⟩
    · right; left
      exact ⟨hp, fun a ha => key a ha⟩
    · right; right; right; right; right; left
      exact ⟨hp, fun a ha => key a ha⟩
  · have key : ∀ a : ℕ, a.Coprime (8 * q * d) → χ (a : ZMod N) = chi0 q d i a * chi8 a := by
      intro a ha
      obtain ⟨ho, hc⟩ := hcop a ha
      obtain ⟨k, hk, hk8⟩ := even_char_two_pow e he ξ hev a ho
      rw [hv a hc, hk, hs, hk8]
    fin_cases i
    · left
      have := level_dvd_of_agree' h8pos (by norm_num) χ hp
        ((ZMod.χ₈).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 8) (fun a ha => by
          rw [key a ha, MulChar.ringHomComp_apply, chi_eight_odd_eq_zmod a (hcop a ha).1]
          simp [chi0])
      exact Nat.le_of_dvd (by norm_num) this
    · right; right; right; right; left
      exact ⟨hp, fun a ha => by rw [key a ha, mul_comm]; rfl⟩
    · right; right; left
      exact ⟨hp, fun a ha => by rw [key a ha, mul_comm]; rfl⟩
    · right; right; right; right; right; right
      exact ⟨hp, fun a ha => by
        rw [key a ha]
        show chDir d a * psDir q a * chi8 a = chi8 a * chDir d a * psDir q a
        ring⟩
end Formalism.MainNotions.ShortIntervalPrimes
