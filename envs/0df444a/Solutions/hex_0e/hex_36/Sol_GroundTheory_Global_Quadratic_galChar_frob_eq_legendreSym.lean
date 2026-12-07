-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.galChar_frob_eq_legendreSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:36:36.110044+00:00
-- url     : https://prove2.me/submissions/d4ac3480-a562-4fd4-8522-96a6271696f5

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_Quadratic_eq_one_or_eq_conj
import Theorems.hex_d7.hex_fe.Thm_GroundTheory_Global_Quadratic_galChar_conj
import Theorems.hex_fb.hex_54.Thm_GroundTheory_Global_Quadratic_conj_sqrtDiscr
import Theorems.hex_ec.hex_87.Thm_GroundTheory_Global_Quadratic_intCast_mem_iff
import Theorems.hex_0e.hex_e4.Thm_P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3
import Theorems.hex_54.hex_60.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_not_mem_of_not_dvd
import Theorems.hex_9d.hex_a0.Thm_GroundTheory_Global_Quadratic_card_quotient_under
import Theorems.hex_4e.hex_33.Thm_GroundTheory_Global_Cyclotomic_card_quotient_under
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K)
    {φ : Gal(K/ℚ)} (hφ : IsArithFrobAt (𝓞 ℚ) φ w.asIdeal) :
    ((galChar K φ : ℂˣ) : ℂ) = ((legendreSym (prime v) (discr K) : ℤ) : ℂ) := by
  have hpr : (prime v).Prime := Fact.out
  set p := prime v with hpdef
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hpr.eq_one_or_self_of_dvd 2
    have h2 := Nat.div_add_mod p 2
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exact absurd ((hpr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
        (by norm_num)).symm hp
    · omega
  have hF : φ • sqrtDiscr K - sqrtDiscr K ^ p ∈ w.asIdeal := by
    have := hφ (sqrtDiscr K)
    rwa [card_quotient_under K v w] at this
  have hpow : sqrtDiscr K ^ p = sqrtDiscr K * ((discr K ^ (p / 2) : ℤ) : 𝓞 K) := by
    rw [hodd, pow_succ, pow_mul, sqrtDiscr_sq', ← hodd]
    push_cast
    ring
  have hδ := sqrtDiscr_not_mem_of_not_dvd K v w h
  have hd0 : ((discr K : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases eq_one_or_eq_conj K φ with hs | hs
  · subst hs
    rw [one_smul, hpow, show sqrtDiscr K - sqrtDiscr K * ((discr K ^ (p / 2) : ℤ) : 𝓞 K) =
      sqrtDiscr K * (((1 - discr K ^ (p / 2) : ℤ)) : 𝓞 K) by push_cast; ring] at hF
    have hm := (w.isPrime.mem_or_mem hF).resolve_left hδ
    rw [intCast_mem_iff K v w, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
    push_cast at hm
    have hsq : IsSquare ((discr K : ℤ) : ZMod p) :=
      (ZMod.euler_criterion p hd0).2 (sub_eq_zero.1 hm).symm
    rw [(legendreSym.eq_one_iff p hd0).2 hsq, map_one]
    norm_num
  · subst hs
    rw [show conj K • sqrtDiscr K = conjRing K (sqrtDiscr K) from rfl, conj_sqrtDiscr, hpow,
      show -sqrtDiscr K - sqrtDiscr K * ((discr K ^ (p / 2) : ℤ) : 𝓞 K) =
      -(sqrtDiscr K * (((1 + discr K ^ (p / 2) : ℤ)) : 𝓞 K)) by push_cast; ring,
      neg_mem_iff] at hF
    have hm := (w.isPrime.mem_or_mem hF).resolve_left hδ
    rw [intCast_mem_iff K v w, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
    push_cast at hm
    have hns : ¬ IsSquare ((discr K : ℤ) : ZMod p) := by
      intro hsq
      have h1 := (ZMod.euler_criterion p hd0).1 hsq
      have h2 : ((discr K : ℤ) : ZMod p) ^ (p / 2) = -1 := by linear_combination hm
      have : Fact (2 < p) := ⟨lt_of_le_of_ne hpr.two_le (Ne.symm hp)⟩
      exact ZMod.neg_one_ne_one (h2.symm.trans h1)
    rw [(legendreSym.eq_neg_one_iff p).2 hns, galChar_conj]
    norm_num
end GroundTheory.Global.Quadratic
