-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinEuler.norm_localLFactor_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:24.55711+00:00
-- url     : https://prove2.me/submissions/49dc344d-7ce8-4089-b9d2-2099f3337609

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dd.hex_eb.Thm_GroundTheory_Global_residueCard_adicCompletion
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar partialLFunction)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinEuler
namespace GlobalTheory.CompanionTheory.RankinEuler
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) {v : Pl} {ν : (Qv v)ˣ →* ℂˣ}
    (hν : IsUnit1 ν) :
    ‖localLFactor ν s - 1‖ ≤ 2 * ((Ideal.absNorm v.asIdeal : ℝ) ^ s.re)⁻¹ := by
  have hq2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← residueCard_adicCompletion]
    exact_mod_cast one_lt_residueCard (K := Qv v)
  have hqpos : 0 < Ideal.absNorm v.asIdeal := by
    have : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ := ((Ideal.absNorm v.asIdeal : ℝ) ^ s.re)⁻¹ with ht
  have htpos : 0 < t := inv_pos.2 (Real.rpow_pos_of_pos (by linarith) _)
  by_cases hu : IsUnramifiedChar ν
  · rw [localLFactor_of_isUnramified hu, residueCard_adicCompletion]
    set x : ℂ := ((ν (unifUnit (Qv v)) : ℂˣ) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) with hx
    have hxn : ‖x‖ = t := by
      rw [hx, norm_mul, hν.2, one_mul, Complex.norm_natCast_cpow_of_pos hqpos, Complex.neg_re,
        Real.rpow_neg (by linarith)]
    have hthalf : t ≤ 1 / 2 := by
      rw [ht, one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := hq2
        _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
    have h1 : (1 : ℝ) / 2 ≤ ‖1 - x‖ := by
      have := norm_sub_norm_le (1 : ℂ) x
      rw [norm_one, hxn] at this
      linarith
    have hne : 1 - x ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      norm_num at h1
    have he : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by
      field_simp
      ring
    rw [he, norm_mul, norm_inv, hxn, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ htpos.le
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · rw [localLFactor_of_not_isUnramified hu, sub_self, norm_zero]
    positivity
end GlobalTheory.CompanionTheory.RankinEuler
