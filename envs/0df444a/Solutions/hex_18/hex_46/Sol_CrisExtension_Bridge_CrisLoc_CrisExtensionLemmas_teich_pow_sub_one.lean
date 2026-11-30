-- Prove2me | solution 1 for CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas.teich_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:41:54.014795+00:00
-- url     : https://prove2.me/submissions/1fbcc494-379c-4a98-8162-3a1983c1bfdb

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
import Theorems.hex_10.hex_c4.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_pow_eq_p_mul
import Theorems.hex_6b.hex_e9.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_theta
import Theorems.hex_57.hex_fa.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_one_add_pow
import Theorems.hex_9a.hex_7c.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_isUnit_one_add
import Theorems.hex_de.hex_87.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_pow_eq_p_mul
import Theorems.hex_64.hex_47.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_mem_jac_of_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtension
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisExtension.Bridge CrisExtension.Bridge.CrisLoc CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
theorem _root_.solution [IsDomain R] (e : Tilt p R) (he : e.untilt = 1)
    (h1 : Tilt.seq 1 e ≠ 1) : ∃ w : Acris p R, IsUnit w ∧
      algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) ^ p - 1 =
        p * (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e - 1) * w) := by
  have hp : p.Prime := Fact.out
  set v : Ainf p R := Ainf.teich p ((frobeniusEquiv (Tilt p R) p).symm e) with hv
  have hvp : v ^ p = Ainf.teich p e := by rw [hv, ← map_pow, frobeniusEquiv_symm_pow_p]
  have hθv : Ainf.theta p R (v - 1) ≠ 0 := by
    rw [map_sub, map_one, hv, Ainf.theta_teich, ← Tilt.seq_zero, Tilt.seq_frobeniusEquiv_symm]
    exact sub_ne_zero.2 h1
  obtain ⟨s, hs⟩ := exists_one_add_pow hp (v - 1)
  rw [add_sub_cancel, hvp] at hs
  set ξ : Ainf p R := (v - 1) ^ (p - 1) + p * (1 + (v - 1) * s) with hξ
  have hθx : Ainf.theta p R (Ainf.teich p e - 1) = 0 := by
    rw [map_sub, map_one, Ainf.theta_teich, he, sub_self]
  have hθξ : Ainf.theta p R ξ = 0 := by
    have := hθx
    rw [hs, map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hθv
  obtain ⟨z, hz, hz'⟩ := exists_pow_eq_p_mul ξ hθξ
  have hξJ := mem_jac_of_theta ξ hθξ
  have hxJ := mem_jac_of_theta _ hθx
  have key : (Ainf.teich p e - 1) ^ (p - 1) =
      ξ ^ p - p * (ξ * (ξ ^ (p - 2) * (1 + (v - 1) * s))) := by
    have e1 : (v - 1) ^ (p - 1) = ξ - p * (1 + (v - 1) * s) := by rw [hξ]; ring
    have e2 : ξ ^ (p - 1) = ξ * ξ ^ (p - 2) := by
      rw [← pow_succ']; congr 1; have := hp.two_le; omega
    have e3 : ξ ^ p = ξ * (ξ * ξ ^ (p - 2)) := by
      rw [← pow_succ', ← pow_succ']; congr 1; have := hp.two_le; omega
    rw [hs, mul_pow, e1, e2, e3]
    ring
  have key' := congrArg (algebraMap (Ainf p R) (Acris p R)) key
  rw [map_pow, map_sub _ (ξ ^ p), map_pow, hz', map_mul, map_natCast, map_mul] at key'
  set x := algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e - 1) with hx
  obtain ⟨t, ht⟩ := exists_one_add_pow hp x
  refine ⟨1 + (x * t + z - algebraMap (Ainf p R) (Acris p R) ξ *
    algebraMap (Ainf p R) (Acris p R) (ξ ^ (p - 2) * (1 + (v - 1) * s))), isUnit_one_add
      (sub_mem (add_mem (Ideal.mul_mem_right _ _ hxJ) hz) (Ideal.mul_mem_right _ _ hξJ)), ?_⟩
  have hx' : algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) = 1 + x := by
    rw [hx, map_sub, map_one]; ring
  rw [hx', ht, key']
  ring
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
