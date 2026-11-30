-- Prove2me | solution 1 for CrisAway.Bridge.CrisLoc.CrisAwayLemmas.exists_pow_eq_p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:36.424833+00:00
-- url     : https://prove2.me/submissions/33d404bf-5b77-4b46-bea5-b8ee6fa19972

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_69.hex_dc.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_mem_jac
import Theorems.hex_22.hex_2a.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_fact_gamma
import Theorems.hex_52.hex_7e.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_pow
import Theorems.hex_ff.hex_84.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_gamma_pow
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisAway
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisAway.Bridge CrisAway.Bridge.CrisLoc CrisAway.Bridge.CrisLoc.CrisAwayLemmas
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [CharZero R]
namespace CrisAway.Bridge.CrisLoc.CrisAwayLemmas
theorem _root_.solution (η : tateModule p R) : ∃ y ∈ (⊥ : Ideal (Acris p R)).jacobson,
    algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1) ^ (p - 1) = p * y := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, c, hx, a, ha⟩ := exists_congr η
  have h0 : Ainf.theta p R a = 0 := by
    have := congrArg (Ainf.theta p R) ha
    rw [map_sub, map_pow, theta_mu, map_mul, map_pow, hx, zero_pow hp.ne_zero,
      zero_pow (by have := hp.two_le; omega), zero_mul, sub_zero, map_mul, map_natCast] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hp.ne_zero)
  refine ⟨algebraMap _ _ a + algebraMap _ _ (AcrisZero.gamma p x hx) *
    (((p - 1)! : ℕ) * algebraMap _ _ c), add_mem (mem_jac (p_dvd_pow a h0))
      (Ideal.mul_mem_right _ _ (mem_jac (p_dvd_gamma_pow x hx))), ?_⟩
  have h1 := fact_gamma p x hx
  rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.cast_mul] at h1
  rw [← map_pow, eq_add_of_sub_eq ha, map_add, map_mul, map_mul, map_pow, map_natCast, ← h1]
  ring
end CrisAway.Bridge.CrisLoc.CrisAwayLemmas
