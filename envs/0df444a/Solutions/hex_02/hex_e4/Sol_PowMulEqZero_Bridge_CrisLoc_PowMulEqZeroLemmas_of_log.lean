-- Prove2me | solution 1 for PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:40.721381+00:00
-- url     : https://prove2.me/submissions/363d330b-60b7-4917-b3e8-e22f52cfdf40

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
import Theorems.hex_9a.hex_16.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_isUnit_of_mem
import Theorems.hex_b1.hex_8d.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_p_mem
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
import Theorems.hex_59.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowMulEqZero
open Ideal Reformulated.AutPerF
open scoped Nat
open PowMulEqZero.Bridge PowMulEqZero.Bridge.CrisLoc PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
theorem _root_.solution [IsDomain R] (e : tateModule p R) {z : Acris p R}
    (hz : Acris.logTeich e * z = 0) :
    (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e.1) - 1) * z = 0 := by
  have he : PreTilt.untilt e.1 = 1 := e.2
  have hu : Ainf.theta p R (Ainf.teich p e.1) = 1 := by rw [Ainf.theta_teich, he]
  have hq : ∀ n, ∃ l d : Acris p R, (p : Acris p R) ^ n * l =
      algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e.1) ^ p ^ n - 1 ∧
      Acris.logTeich e = l + p ^ n * d := fun n => by
    obtain ⟨l, h1, h2⟩ := Acris.exists_quot _ hu n
    obtain ⟨d, hd⟩ := (Acris.eval_eq_zero_iff n (Acris.logTeich e - algebraMap _ _ l)).1
      (by rw [map_sub, Acris.eval_algebraMap, sub_eq_zero]; exact h2)
    refine ⟨algebraMap _ _ l, d, ?_, by linear_combination hd⟩
    have := congrArg (algebraMap (AcrisZero p R) (Acris p R)) h1
    rw [map_mul, map_pow, map_natCast, map_sub, map_pow, map_one] at this
    exact this
  apply step e.1 he
  have h2 := @step p _ R _ _ _ _ (e.1 ^ p) (by rw [map_pow, he, one_pow]) z
  rw [map_pow, map_pow, ← pow_mul, ← sq] at h2
  apply h2
  generalize algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e.1) = u at hq ⊢
  refine Acris.eq_zero_of_forall_dvd fun n => ?_
  obtain ⟨y, -, hy, -⟩ := hq 2
  obtain ⟨c, hc⟩ := tower p (u ^ p ^ 2) y hy.symm n
  obtain ⟨l, d, hl, hd⟩ := hq (2 + n)
  rw [pow_add p 2 n, pow_mul, hc] at hl
  have h3 : (p : Acris p R) ^ 2 * l = (u ^ p ^ 2 - 1) * (1 + p * c) :=
    Acris.p_pow_mul_cancel n (by linear_combination hl)
  have hun : IsUnit (1 + (p : Acris p R) * c) := isUnit_of_mem (Ideal.mul_mem_right _ _ p_mem)
  rw [← hun.dvd_mul_left]
  refine ⟨-(p ^ 4 * d * z), ?_⟩
  rw [hd] at hz
  linear_combination (p : Acris p R) ^ 2 * hz - z * h3
end PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
